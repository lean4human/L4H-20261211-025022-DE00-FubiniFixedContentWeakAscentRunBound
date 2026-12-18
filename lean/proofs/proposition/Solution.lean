import Mathlib
import Target

private lemma foldl_min_le_init (a : ℕ) (l : List ℕ) :
    List.foldl Nat.min a l ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (Nat.min a x)) (Nat.min_le_left a x)

private lemma foldl_min_le_mem (a : ℕ) (l : List ℕ) :
    ∀ x ∈ l, List.foldl Nat.min a l ≤ x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (foldl_min_le_init (Nat.min a x) ys) (Nat.min_le_right a x)
    · exact ih (Nat.min a y) x hmem

private lemma le_foldl_min (a b : ℕ) (l : List ℕ)
    (ha : b ≤ a) (hl : ∀ x ∈ l, b ≤ x) :
    b ≤ List.foldl Nat.min a l := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact le_min ha (hl y (List.mem_cons_self ..))
    · intro x hx
      exact hl x (List.mem_cons_of_mem y hx)

private lemma weakAscentMaximum_le_m {m : ℕ} (content : Fin m → ℕ) :
    weakAscentMaximum content ≤ m :=
  foldl_min_le_init m _

private lemma one_le_weakAscentMaximum {m : ℕ} (content : Fin m → ℕ) (hm : 0 < m) :
    1 ≤ weakAscentMaximum content := by
  unfold weakAscentMaximum
  apply le_foldl_min
  · omega
  · intro x hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    omega

private lemma weakAscentMaximum_le_bound {m : ℕ} (content : Fin m → ℕ)
    {k : ℕ} (hk : k < m - 1) :
    weakAscentMaximum content ≤ k + 1 + (weakAscentSuffix content (k + 2) + 1) / 2 := by
  unfold weakAscentMaximum
  apply foldl_min_le_mem
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

private lemma le_weakAscentMaximum {m : ℕ} (content : Fin m → ℕ) {r : ℕ}
    (hr_m : r ≤ m)
    (hr_k : ∀ k < m - 1, r ≤ k + 1 + (weakAscentSuffix content (k + 2) + 1) / 2) :
    r ≤ weakAscentMaximum content := by
  unfold weakAscentMaximum
  apply le_foldl_min
  · exact hr_m
  · intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact hr_k k (List.mem_range.mp hk)

private lemma weakAscentMaximum_suffix_bound {m : ℕ} (content : Fin m → ℕ)
    {t : ℕ} (ht2 : 2 ≤ t) (htr : t ≤ weakAscentMaximum content) :
    2 * (weakAscentMaximum content - t) + 1 ≤ weakAscentSuffix content t := by
  have hm : weakAscentMaximum content ≤ m := weakAscentMaximum_le_m content
  have hk : t - 2 < m - 1 := by omega
  have hle := weakAscentMaximum_le_bound content hk
  have ht_eq : t - 2 + 2 = t := by omega
  rw [ht_eq] at hle
  omega

private lemma card_filter_ge_eq_suffix {n m : ℕ} (content : Fin m → ℕ)
    (word : Fin n → Fin m)
    (hcont : ∀ rank : Fin m,
      (Finset.univ.filter (fun i : Fin n => word i = rank)).card = content rank)
    (t : ℕ) :
    (Finset.univ.filter (fun i : Fin n => t ≤ (word i).val)).card =
      weakAscentSuffix content t := by
  have hset :
      Finset.univ.filter (fun i : Fin n => t ≤ (word i).val) =
      (Finset.univ.filter (fun x : Fin m => t < x.val + 1)).biUnion
        (fun x => Finset.univ.filter (fun i : Fin n => word i = x)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hi
      exact ⟨word i, by omega, rfl⟩
    · rintro ⟨x, hx, hwi⟩
      rw [hwi]
      omega
  rw [hset, Finset.card_biUnion]
  · unfold weakAscentSuffix
    refine Finset.sum_congr rfl ?_
    intro x _
    exact hcont x
  · intro x _ y _ hxy
    simp only [Function.onFun, Finset.disjoint_left]
    intro i hix hiy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
    exact hxy (hix.symm.trans hiy)

private lemma card_fin_filter_ge (r k : ℕ) :
    (Finset.univ.filter (fun a : Fin r => k ≤ a.val)).card = r - k := by
  have hbij :
      (Finset.univ.filter (fun a : Fin r => k ≤ a.val)).card =
      (Finset.Ico k r).card := by
    apply Finset.card_bij (fun a _ => a.val)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_Ico.mpr ⟨ha, a.isLt⟩
    · intro a₁ _ a₂ _ h
      exact Fin.ext h
    · intro x hx
      rcases Finset.mem_Ico.mp hx with ⟨hxk, hxr⟩
      exact ⟨⟨x, hxr⟩, by simp [hxk], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma weakAscent_upper_bound {n m : ℕ} (content : Fin m → ℕ)
    (word : Fin n → Fin m) (hadm : weakAscentAdmissible content word) :
    weakAscentRunCount word ≤ weakAscentMaximum content := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter (weakAscentRunLeader word)
  let r : ℕ := L.card
  have hrc : weakAscentRunCount word = r := by
    unfold weakAscentRunCount
    congr 1
  rw [hrc]
  let l : Fin r ↪o Fin n := L.orderEmbOfFin rfl
  have hl_mem : ∀ a : Fin r, weakAscentRunLeader word (l a) := by
    intro a
    have h := L.orderEmbOfFin_mem rfl a
    exact (Finset.mem_filter.mp h).2
  have hl_val_aux : ∀ j (hj : j < r), j ≤ (word (l ⟨j, hj⟩)).val := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : j < r := Nat.lt_of_succ_lt hj
      have hprev := ih hj'
      have hlt_idx : l ⟨j, hj'⟩ < l ⟨j + 1, hj⟩ :=
        l.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hlt_val : word (l ⟨j, hj'⟩) < word (l ⟨j + 1, hj⟩) :=
        hadm.2 _ _ hlt_idx (hl_mem ⟨j, hj'⟩) (hl_mem ⟨j + 1, hj⟩)
      have hlt_nat : (word (l ⟨j, hj'⟩)).val < (word (l ⟨j + 1, hj⟩)).val := hlt_val
      omega
  have hl_val : ∀ a : Fin r, a.val ≤ (word (l a)).val := by
    intro a
    exact hl_val_aux a.val a.isLt
  have hr_le_m : r ≤ m := by
    by_cases hr0 : r = 0
    · omega
    · have hlt : r - 1 < r := by omega
      have h1 : r - 1 ≤ (word (l ⟨r - 1, hlt⟩)).val := hl_val_aux (r - 1) hlt
      have h2 : (word (l ⟨r - 1, hlt⟩)).val < m := (word (l ⟨r - 1, hlt⟩)).isLt
      omega
  apply le_weakAscentMaximum content hr_le_m
  intro k hk
  by_cases hkr : r ≤ k + 1
  · omega
  · have hkr' : k + 1 < r := by omega
    let A : Finset (Fin n) := (Finset.univ.filter (fun a : Fin r => k + 2 ≤ a.val)).image l
    let pred : Fin r → Fin n := fun b =>
      ⟨(l b).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (l b).isLt⟩
    let B : Finset (Fin n) := (Finset.univ.filter (fun b : Fin r => k + 1 ≤ b.val)).image pred
    have hl_pos : ∀ b : Fin r, k + 1 ≤ b.val → 0 < (l b).val := by
      intro b hb
      have h0r : 0 < r := by omega
      have hlt : l ⟨0, h0r⟩ < l b := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hlt_nat : (l ⟨0, h0r⟩).val < (l b).val := hlt
      omega
    have hpred_val : ∀ b : Fin r, k + 1 ≤ b.val → (pred b).val + 1 = (l b).val := by
      intro b hb
      have hpos := hl_pos b hb
      change (l b).val - 1 + 1 = (l b).val
      omega
    have hpred_gt : ∀ b : Fin r, k + 1 ≤ b.val → word (l b) < word (pred b) := by
      intro b hb
      exact hl_mem b (pred b) (hpred_val b hb)
    have hpred_not_leader : ∀ b : Fin r, k + 1 ≤ b.val → ¬ weakAscentRunLeader word (pred b) := by
      intro b hb hlead
      have hlt_idx : pred b < l b := by
        apply Fin.lt_def.mpr
        have hv := hpred_val b hb
        omega
      have h1 : word (pred b) < word (l b) := hadm.2 _ _ hlt_idx hlead (hl_mem b)
      have h2 : word (l b) < word (pred b) := hpred_gt b hb
      exact lt_asymm h1 h2
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      rcases Finset.mem_image.mp hiA with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hiB with ⟨b, hb, hba⟩
      have hb_ge : k + 1 ≤ b.val := (Finset.mem_filter.mp hb).2
      exact hpred_not_leader b hb_ge (by rw [hba]; exact hl_mem a)
    have hsub : A ∪ B ⊆ Finset.univ.filter (fun i : Fin n => k + 2 ≤ (word i).val) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp hi with hiA | hiB
      · rcases Finset.mem_image.mp hiA with ⟨a, ha, rfl⟩
        have ha_ge : k + 2 ≤ a.val := (Finset.mem_filter.mp ha).2
        have hv := hl_val a
        omega
      · rcases Finset.mem_image.mp hiB with ⟨b, hb, rfl⟩
        have hb_ge : k + 1 ≤ b.val := (Finset.mem_filter.mp hb).2
        have hv := hl_val b
        have hgt : (word (l b)).val < (word (pred b)).val := hpred_gt b hb_ge
        omega
    have hcardA : A.card = r - (k + 2) := by
      rw [Finset.card_image_of_injective _ l.injective, card_fin_filter_ge]
    have hcardB : B.card = r - (k + 1) := by
      rw [Finset.card_image_of_injOn]
      · exact card_fin_filter_ge r (k + 1)
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 : k + 1 ≤ b₁.val := (Finset.mem_filter.mp hb₁).2
        have h2 : k + 1 ≤ b₂.val := (Finset.mem_filter.mp hb₂).2
        have hp1 := hpred_val b₁ h1
        have hp2 := hpred_val b₂ h2
        have hval : (pred b₁).val = (pred b₂).val := congrArg Fin.val heq
        have hl_eq : l b₁ = l b₂ := Fin.ext (by omega)
        exact l.injective hl_eq
    have hsum : (r - (k + 2)) + (r - (k + 1)) ≤ weakAscentSuffix content (k + 2) := by
      calc (r - (k + 2)) + (r - (k + 1))
          = A.card + B.card := by rw [hcardA, hcardB]
        _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ.filter (fun i : Fin n => k + 2 ≤ (word i).val)).card :=
            Finset.card_le_card hsub
        _ = weakAscentSuffix content (k + 2) :=
            card_filter_ge_eq_suffix content word hadm.1 (k + 2)
    omega

private def flatMapReplicate {m : ℕ} (f : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun x => List.replicate (f x) x)

private lemma flatMapReplicate_length {m : ℕ} (f : Fin m → ℕ) :
    (flatMapReplicate f).length = Finset.sum Finset.univ f := by
  unfold flatMapReplicate
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [← Fin.sum_univ_def]

private lemma flatMapReplicate_count {m : ℕ} (f : Fin m → ℕ) (x : Fin m) :
    (flatMapReplicate f).count x = f x := by
  unfold flatMapReplicate
  rw [List.count_flatMap]
  have hfn : (List.count x ∘ fun y => List.replicate (f y) y) =
      (fun y : Fin m => if y = x then f y else 0) := by
    funext y
    simp only [Function.comp_apply, List.count_replicate]
    by_cases h : y = x
    · simp [h]
    · simp [h]
  rw [hfn, ← Fin.sum_univ_def, Finset.sum_ite_eq']
  simp

private lemma flatMapReplicate_pairwise {m : ℕ} (f : Fin m → ℕ) :
    (flatMapReplicate f).Pairwise (· ≤ ·) := by
  unfold flatMapReplicate
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro x _
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · have hfr : (List.finRange m).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [Fin.lt_def, hij]
    refine hfr.imp ?_
    intro x y hxy a ha b hb
    rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
    exact le_of_lt hxy

private lemma flatMapReplicate_getElem_mono {m : ℕ} (f : Fin m → ℕ)
    {i j : ℕ} (hi : i < (flatMapReplicate f).length)
    (hj : j < (flatMapReplicate f).length) (hij : i ≤ j) :
    (flatMapReplicate f)[i] ≤ (flatMapReplicate f)[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (flatMapReplicate_pairwise f)) i j hi hj hlt

private lemma card_fin_getElem_eq_count {α : Type*} [DecidableEq α]
    (L : List α) {k : ℕ} (hk : L.length = k) (x : α) :
    (Finset.univ.filter (fun i : Fin k => L[i.val]'(by omega) = x)).card = L.count x := by
  subst hk
  have h1 : (Finset.univ.filter (fun i : Fin L.length => L[i.val] = x)).card =
      ((List.finRange L.length).filter (fun i => decide (L[i.val] = x))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
    congr 1
    ext i
    simp
  rw [h1, ← List.countP_eq_length_filter]
  have hmap : L = (List.finRange L.length).map (fun i : Fin L.length => L[i.val]) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  conv_rhs => rw [hmap]
  rw [List.count_eq_countP, List.countP_map]
  rfl

private lemma card_fin_getElem_ge_eq_sum {m k : ℕ} (f : Fin m → ℕ)
    (hk : (flatMapReplicate f).length = k) (t : ℕ) :
    (Finset.univ.filter (fun i : Fin k => t ≤ ((flatMapReplicate f)[i.val]'(by omega)).val)).card =
      Finset.sum (Finset.univ.filter (fun x : Fin m => t ≤ x.val)) f := by
  have hset :
      Finset.univ.filter (fun i : Fin k => t ≤ ((flatMapReplicate f)[i.val]'(by omega)).val) =
      (Finset.univ.filter (fun x : Fin m => t ≤ x.val)).biUnion
        (fun x => Finset.univ.filter (fun i : Fin k => (flatMapReplicate f)[i.val]'(by omega) = x)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hi
      exact ⟨(flatMapReplicate f)[i.val]'(by omega), hi, rfl⟩
    · rintro ⟨x, hx, hEq⟩
      rw [hEq]
      exact hx
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro x _
    rw [card_fin_getElem_eq_count (flatMapReplicate f) hk x]
    exact flatMapReplicate_count f x
  · intro x _ y _ hxy
    simp only [Function.onFun, Finset.disjoint_left]
    intro i hix hiy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
    exact hxy (hix.symm.trans hiy)

private lemma weakAscent_attain_one {m : ℕ} (content : Fin m → ℕ)
    (hm : 0 < m) (hpos : ∀ i : Fin m, 0 < content i) :
    let n := Finset.sum Finset.univ content
    ∃ word : Fin n → Fin m,
      weakAscentAdmissible content word ∧ weakAscentRunCount word = 1 := by
  classical
  intro n
  have hlen : (flatMapReplicate content).length = n := flatMapReplicate_length content
  have hn : 0 < n := by
    have h0 : 0 < content ⟨0, hm⟩ := hpos ⟨0, hm⟩
    have hle : content ⟨0, hm⟩ ≤ Finset.sum Finset.univ content :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  let word : Fin n → Fin m := fun i => (flatMapReplicate content)[i.val]'(by omega)
  have hcont : ∀ rank : Fin m,
      (Finset.univ.filter (fun i : Fin n => word i = rank)).card = content rank := by
    intro rank
    have h := card_fin_getElem_eq_count (flatMapReplicate content) hlen rank
    rw [h]
    exact flatMapReplicate_count content rank
  have hlead : ∀ i : Fin n, weakAscentRunLeader word i ↔ i.val = 0 := by
    intro i
    constructor
    · intro hi
      by_contra hne
      have hprev_lt : i.val - 1 < n := by omega
      have hlt : word i < word ⟨i.val - 1, hprev_lt⟩ := hi ⟨i.val - 1, hprev_lt⟩ (by dsimp; omega)
      have hle : word ⟨i.val - 1, hprev_lt⟩ ≤ word i :=
        flatMapReplicate_getElem_mono content (by omega) (by omega) (by dsimp; omega)
      exact not_lt_of_ge hle hlt
    · intro hi0 prev hprev
      omega
  refine ⟨word, ⟨hcont, ?_⟩, ?_⟩
  · intro i j hij hi hj
    have hi0 := (hlead i).mp hi
    have hj0 := (hlead j).mp hj
    have : i.val < j.val := hij
    omega
  · unfold weakAscentRunCount
    have hset : Finset.univ.filter (weakAscentRunLeader word) = {⟨0, hn⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      exact hlead i
    rw [hset, Finset.card_singleton]

private lemma weakAscent_attain_ge_two {m : ℕ} (content : Fin m → ℕ)
    (hpos : ∀ i : Fin m, 0 < content i)
    (hr2 : 2 ≤ weakAscentMaximum content) :
    let n := Finset.sum Finset.univ content
    ∃ word : Fin n → Fin m,
      weakAscentAdmissible content word ∧ weakAscentRunCount word = weakAscentMaximum content := by
  classical
  intro n
  let r := weakAscentMaximum content
  have hr_m : r ≤ m := weakAscentMaximum_le_m content
  let rem : Fin m → ℕ := fun x => if x.val < r then content x - 1 else content x
  have hrem_add : ∀ x : Fin m, (if x.val < r then 1 else 0) + rem x = content x := by
    intro x
    have hx := hpos x
    dsimp only [rem]
    split_ifs <;> omega
  have hcard_lt_r : (Finset.univ.filter (fun x : Fin m => x.val < r)).card = r := by
    have hbij :
        (Finset.univ.filter (fun x : Fin m => x.val < r)).card = (Finset.range r).card := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h
        exact Fin.ext h
      · intro y hy
        have hyr : y < r := Finset.mem_range.mp hy
        exact ⟨⟨y, by omega⟩, by simp [hyr], rfl⟩
    rw [hbij, Finset.card_range]
  have hL_add : r + (flatMapReplicate rem).length = n := by
    rw [flatMapReplicate_length]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun x _ => hrem_add x)
    rw [Finset.sum_add_distrib] at hsum
    have h1 : Finset.sum Finset.univ (fun x : Fin m => if x.val < r then 1 else 0) = r := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hcard_lt_r]
    rw [h1] at hsum
    exact hsum
  have hrem_suffix : ∀ t, 2 ≤ t → t ≤ r →
      r - t + 1 ≤ Finset.sum (Finset.univ.filter (fun x : Fin m => t ≤ x.val)) rem := by
    intro t ht2 htr
    have hbound : 2 * (r - t) + 1 ≤ weakAscentSuffix content t :=
      weakAscentMaximum_suffix_bound content ht2 htr
    let S := Finset.univ.filter (fun x : Fin m => t ≤ x.val)
    have hsum : Finset.sum S (fun x : Fin m => if x.val < r then 1 else 0) + Finset.sum S rem =
        Finset.sum S content := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => hrem_add x)
    have hsuf : Finset.sum S content = weakAscentSuffix content t := by
      unfold weakAscentSuffix
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard_ico :
        (Finset.univ.filter (fun x : Fin m => t ≤ x.val ∧ x.val < r)).card = r - t := by
      have hbij :
          (Finset.univ.filter (fun x : Fin m => t ≤ x.val ∧ x.val < r)).card =
          (Finset.Ico t r).card := by
        apply Finset.card_bij (fun x _ => x.val)
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
          exact Finset.mem_Ico.mpr ⟨h1, h2⟩
        · intro x₁ _ x₂ _ h
          exact Fin.ext h
        · intro y hy
          rcases Finset.mem_Ico.mp hy with ⟨h1, h2⟩
          exact ⟨⟨y, by omega⟩, by simp [h1, h2], rfl⟩
      rw [hbij, Nat.card_Ico]
    have h1 : Finset.sum S (fun x : Fin m => if x.val < r then 1 else 0) = r - t := by
      rw [← Finset.sum_filter]
      have hfilt : S.filter (fun x : Fin m => x.val < r) =
          Finset.univ.filter (fun x : Fin m => t ≤ x.val ∧ x.val < r) := by
        ext x
        simp [S]
      rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one, hcard_ico]
    change r - t + 1 ≤ Finset.sum S rem
    omega
  have hr_len : r - 1 ≤ (flatMapReplicate rem).length := by
    have h2 := hrem_suffix 2 le_rfl hr2
    have hle : Finset.sum (Finset.univ.filter (fun x : Fin m => 2 ≤ x.val)) rem ≤
        Finset.sum Finset.univ rem :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hlen_eq : (flatMapReplicate rem).length = Finset.sum Finset.univ rem :=
      flatMapReplicate_length rem
    omega
  have hL_len : (flatMapReplicate rem).length = n - r := by omega
  have h2r_le_n : 2 * r - 1 ≤ n := by omega
  let d : ℕ := n + 1 - 2 * r
  have hd_def : d = n + 1 - 2 * r := rfl
  have hd_eq : d + (r - 1) = n - r := by omega
  have hcap : ∀ j (hj : j < r - 1), j + 2 ≤ ((flatMapReplicate rem)[d + j]'(by omega)).val := by
    intro j hj
    by_contra hlt
    have hlt' : ((flatMapReplicate rem)[d + j]'(by omega)).val < j + 2 := by omega
    have hsub :
        Finset.univ.filter (fun p : Fin (n - r) => j + 2 ≤ ((flatMapReplicate rem)[p.val]'(by omega)).val) ⊆
        Finset.univ.filter (fun p : Fin (n - r) => d + j + 1 ≤ p.val) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hp_le
      have hp_le' : p.val ≤ d + j := by omega
      have hmono : (flatMapReplicate rem)[p.val]'(by omega) ≤ (flatMapReplicate rem)[d + j]'(by omega) :=
        flatMapReplicate_getElem_mono rem (by omega) (by omega) hp_le'
      have hmono_val : ((flatMapReplicate rem)[p.val]'(by omega)).val ≤
          ((flatMapReplicate rem)[d + j]'(by omega)).val := hmono
      omega
    have hcard_lhs := card_fin_getElem_ge_eq_sum rem hL_len (j + 2)
    have hcard_rhs := card_fin_filter_ge (n - r) (d + j + 1)
    have hcard_le := Finset.card_le_card hsub
    rw [hcard_lhs, hcard_rhs] at hcard_le
    have hsuf := hrem_suffix (j + 2) (by omega) (by omega)
    omega
  let toFun : Fin r ⊕ Fin (n - r) → Fin n := fun x =>
    match x with
    | Sum.inl a =>
      if a.val = 0 then ⟨0, by omega⟩ else ⟨d + 2 * a.val, by have := a.isLt; omega⟩
    | Sum.inr b =>
      if b.val ≤ d then ⟨b.val + 1, by have := b.isLt; omega⟩
      else ⟨2 * b.val - d + 1, by have := b.isLt; omega⟩
  let invFun : Fin n → Fin r ⊕ Fin (n - r) := fun i =>
    if h0 : i.val = 0 then Sum.inl ⟨0, by omega⟩
    else if h1 : i.val ≤ d + 1 then Sum.inr ⟨i.val - 1, by have := i.isLt; omega⟩
    else if h2 : (i.val - (d + 2)) % 2 = 0 then Sum.inl ⟨(i.val - (d + 2)) / 2 + 1, by have := i.isLt; omega⟩
    else Sum.inr ⟨d + 1 + (i.val - (d + 2)) / 2, by have := i.isLt; omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    rcases x with a | b
    · have ha := a.isLt
      dsimp only [toFun]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ite_true, invFun, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext ha0.symm)
      · simp only [ha0, ite_false, invFun]
        have h1 : ¬ (d + 2 * a.val = 0) := by omega
        have h2 : ¬ (d + 2 * a.val ≤ d + 1) := by omega
        have h3 : (d + 2 * a.val - (d + 2)) % 2 = 0 := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have hb := b.isLt
      dsimp only [toFun]
      by_cases hbd : b.val ≤ d
      · simp only [hbd, ite_true, invFun]
        have h1 : ¬ (b.val + 1 = 0) := by omega
        have h2 : b.val + 1 ≤ d + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp))
      · simp only [hbd, ite_false, invFun]
        have h1 : ¬ (2 * b.val - d + 1 = 0) := by omega
        have h2 : ¬ (2 * b.val - d + 1 ≤ d + 1) := by omega
        have h3 : ¬ ((2 * b.val - d + 1 - (d + 2)) % 2 = 0) := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  have hright : Function.RightInverse invFun toFun := by
    intro i
    have hi := i.isLt
    dsimp only [invFun]
    split_ifs with h0 h1 h2
    · apply Fin.ext; dsimp [toFun]; omega
    · apply Fin.ext
      dsimp [toFun]
      have : i.val - 1 ≤ d := by omega
      simp only [this, ite_true]
      omega
    · apply Fin.ext
      dsimp [toFun]
      omega
    · apply Fin.ext
      dsimp [toFun]
      have : ¬ (d + 1 + (i.val - (d + 2)) / 2 ≤ d) := by omega
      simp only [this, ite_false]
      omega
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := ⟨toFun, invFun, hleft, hright⟩
  let word : Fin n → Fin m := fun i =>
    match e.symm i with
    | Sum.inl a => ⟨a.val, by have := a.isLt; omega⟩
    | Sum.inr b => (flatMapReplicate rem)[b.val]'(by have := b.isLt; omega)
  have hword_inl : ∀ a : Fin r, word (e (Sum.inl a)) = ⟨a.val, by have := a.isLt; omega⟩ := by
    intro a
    dsimp only [word]
    rw [e.symm_apply_apply]
  have hword_inr : ∀ b : Fin (n - r), word (e (Sum.inr b)) = (flatMapReplicate rem)[b.val]'(by have := b.isLt; omega) := by
    intro b
    dsimp only [word]
    rw [e.symm_apply_apply]
  have hcont : ∀ rank : Fin m,
      (Finset.univ.filter (fun i : Fin n => word i = rank)).card = content rank := by
    intro rank
    have hbij :
        (Finset.univ.filter (fun i : Fin n => word i = rank)).card =
        (Finset.univ.filter (fun x : Fin r ⊕ Fin (n - r) => word (e x) = rank)).card := by
      apply Finset.card_bij (fun i _ => e.symm i)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [e.apply_symm_apply]
        exact hi
      · intro i₁ _ i₂ _ h
        exact e.symm.injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨e x, by simp [hx], e.symm_apply_apply x⟩
    rw [hbij]
    let S1 : Finset (Fin r ⊕ Fin (n - r)) :=
      (Finset.univ.filter (fun a : Fin r => a.val = rank.val)).image Sum.inl
    let S2 : Finset (Fin r ⊕ Fin (n - r)) :=
      (Finset.univ.filter (fun b : Fin (n - r) => (flatMapReplicate rem)[b.val]'(by have := b.isLt; omega) = rank)).image Sum.inr
    have hsplit :
        Finset.univ.filter (fun x : Fin r ⊕ Fin (n - r) => word (e x) = rank) = S1 ∪ S2 := by
      ext x
      rcases x with a | b
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, S1, S2, hword_inl, Fin.ext_iff, Sum.inl.injEq, reduceCtorEq,
          and_false, exists_false, or_false]
        exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨a₁, h1, h2⟩ => h2 ▸ h1⟩
      · simp [S1, S2, hword_inr]
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
      cases h
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hS1 : S1.card = if rank.val < r then 1 else 0 := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      by_cases hrk : rank.val < r
      · have hfilt : Finset.univ.filter (fun a : Fin r => a.val = rank.val) = {⟨rank.val, hrk⟩} := by
          ext a
          simp [Fin.ext_iff]
        rw [hfilt, Finset.card_singleton]
        simp [hrk]
      · have hfilt : Finset.univ.filter (fun a : Fin r => a.val = rank.val) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := a.isLt
          omega
        rw [hfilt, Finset.card_empty]
        simp [hrk]
    have hS2 : S2.card = rem rank := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      rw [card_fin_getElem_eq_count (flatMapReplicate rem) hL_len rank]
      exact flatMapReplicate_count rem rank
    rw [hS1, hS2]
    exact hrem_add rank
  have hlead_inl : ∀ a : Fin r, weakAscentRunLeader word (e (Sum.inl a)) := by
    intro a prev hprev
    have ha := a.isLt
    rw [hword_inl]
    by_cases ha0 : a.val = 0
    · have he0 : (e (Sum.inl a)).val = 0 := by
        change (toFun (Sum.inl a)).val = 0
        simp [toFun, ha0]
      omega
    · have hea : (e (Sum.inl a)).val = d + 2 * a.val := by
        change (toFun (Sum.inl a)).val = d + 2 * a.val
        simp [toFun, ha0]
      have hprev_eq : prev = e (Sum.inr ⟨d + a.val - 1, by omega⟩) := by
        apply Fin.ext
        change prev.val = (toFun (Sum.inr ⟨d + a.val - 1, by omega⟩)).val
        dsimp only [toFun]
        split_ifs <;> dsimp <;> omega
      rw [hprev_eq, hword_inr]
      have hc := hcap (a.val - 1) (by omega)
      have hidx : d + a.val - 1 = d + (a.val - 1) := by omega
      apply Fin.lt_def.mpr
      dsimp only
      simp only [hidx]
      omega
  have hlead_inr : ∀ b : Fin (n - r), ¬ weakAscentRunLeader word (e (Sum.inr b)) := by
    intro b hlead
    have hb := b.isLt
    by_cases hbd : b.val ≤ d
    · have heb : (e (Sum.inr b)).val = b.val + 1 := by
        change (toFun (Sum.inr b)).val = b.val + 1
        simp [toFun, hbd]
      by_cases hb0 : b.val = 0
      · have hprev_eq : (⟨0, by omega⟩ : Fin n) = e (Sum.inl ⟨0, by omega⟩) := by
          apply Fin.ext
          change 0 = (toFun (Sum.inl ⟨0, by omega⟩)).val
          simp [toFun]
        have hlt := hlead ⟨0, by omega⟩ (by dsimp; omega)
        rw [hprev_eq, hword_inl] at hlt
        have hlt_val : (word (e (Sum.inr b))).val < 0 := hlt
        omega
      · let prev : Fin n := e (Sum.inr ⟨b.val - 1, by omega⟩)
        have hprev_val : prev.val = b.val := by
          change (toFun (Sum.inr ⟨b.val - 1, by omega⟩)).val = b.val
          dsimp only [toFun]
          split_ifs <;> dsimp <;> omega
        have hlt := hlead prev (by omega)
        rw [hword_inr, hword_inr] at hlt
        have hle : (flatMapReplicate rem)[b.val - 1]'(by omega) ≤
            (flatMapReplicate rem)[b.val]'(by omega) :=
          flatMapReplicate_getElem_mono rem (by omega) (by omega) (by omega)
        exact not_lt_of_ge hle hlt
    · have hbd' : d < b.val := by omega
      have heb : (e (Sum.inr b)).val = 2 * b.val - d + 1 := by
        change (toFun (Sum.inr b)).val = 2 * b.val - d + 1
        simp [toFun, not_le.mpr hbd']
      let prev : Fin n := e (Sum.inl ⟨b.val - d, by omega⟩)
      have hprev_val : prev.val = 2 * b.val - d := by
        change (toFun (Sum.inl ⟨b.val - d, by omega⟩)).val = 2 * b.val - d
        dsimp only [toFun]
        split_ifs <;> dsimp <;> omega
      have hlt := hlead prev (by omega)
      rw [hword_inr, hword_inl] at hlt
      have hc := hcap (b.val - d) (by omega)
      have hidx : b.val = d + (b.val - d) := by omega
      have hlt_val : ((flatMapReplicate rem)[b.val]'(by omega)).val < b.val - d := hlt
      have hc' : b.val - d + 2 ≤ ((flatMapReplicate rem)[b.val]'(by omega)).val := by
        simpa [← hidx] using hc
      omega
  have hlead_iff : ∀ i : Fin n,
      weakAscentRunLeader word i ↔ ∃ a : Fin r, i = e (Sum.inl a) := by
    intro i
    constructor
    · intro hi
      cases hx : e.symm i with
      | inl a =>
        exact ⟨a, by rw [← e.apply_symm_apply i, hx]⟩
      | inr b =>
        exfalso
        have hi' : i = e (Sum.inr b) := by rw [← e.apply_symm_apply i, hx]
        rw [hi'] at hi
        exact hlead_inr b hi
    · rintro ⟨a, rfl⟩
      exact hlead_inl a
  refine ⟨word, ⟨hcont, ?_⟩, ?_⟩
  · intro i j hij hi hj
    rcases (hlead_iff i).mp hi with ⟨a₁, rfl⟩
    rcases (hlead_iff j).mp hj with ⟨a₂, rfl⟩
    have ha₁ := a₁.isLt
    have ha₂ := a₂.isLt
    rw [hword_inl, hword_inl]
    have hlt_e : (toFun (Sum.inl a₁)).val < (toFun (Sum.inl a₂)).val := hij
    dsimp only [toFun] at hlt_e
    apply Fin.lt_def.mpr
    dsimp only
    split_ifs at hlt_e <;> dsimp at hlt_e <;> omega
  · unfold weakAscentRunCount
    have hset : Finset.univ.filter (weakAscentRunLeader word) =
        Finset.univ.image (fun a : Fin r => e (Sum.inl a)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [hlead_iff i]
      exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
    rw [hset, Finset.card_image_of_injective _ (fun x y h => Sum.inl_injective (e.injective h)),
      Finset.card_fin]

theorem wishpool_solution : wishpool_target_prop := by
  intro m content hm hpos
  refine ⟨?_, ?_⟩
  · intro word hadm
    exact weakAscent_upper_bound content word hadm
  · have h1 : 1 ≤ weakAscentMaximum content := one_le_weakAscentMaximum content hm
    by_cases h2 : 2 ≤ weakAscentMaximum content
    · exact weakAscent_attain_ge_two content hpos h2
    · have heq : weakAscentMaximum content = 1 := by omega
      rw [heq]
      exact weakAscent_attain_one content hm hpos
