import Mathlib

def weakAscentRunLeader {n m : ℕ} (word : Fin n → Fin m) (i : Fin n) : Prop :=
  ∀ previous : Fin n, previous.val + 1 = i.val → word i < word previous

noncomputable def weakAscentRunCount {n m : ℕ} (word : Fin n → Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter (weakAscentRunLeader word)).card

def weakAscentAdmissible {n m : ℕ} (content : Fin m → ℕ) (word : Fin n → Fin m) : Prop :=
  (∀ rank : Fin m, (Finset.univ.filter (fun i : Fin n => word i = rank)).card = content rank) ∧
    (∀ i j : Fin n, i < j → weakAscentRunLeader word i → weakAscentRunLeader word j →
      word i < word j)

def weakAscentSuffix {m : ℕ} (content : Fin m → ℕ) (t : ℕ) : ℕ :=
  Finset.sum (Finset.univ.filter (fun i : Fin m => t < i.val + 1)) content

def weakAscentMaximum {m : ℕ} (content : Fin m → ℕ) : ℕ :=
  List.foldl Nat.min m ((List.range (m - 1)).map (fun k =>
    k + 1 + (weakAscentSuffix content (k + 2) + 1) / 2))

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (content : Fin m → ℕ), 0 < m → (∀ i : Fin m, 0 < content i) →
    let n := Finset.sum Finset.univ content
    let maximum := weakAscentMaximum content
    (∀ word : Fin n → Fin m,
      weakAscentAdmissible content word → weakAscentRunCount word ≤ maximum) ∧
    (∃ word : Fin n → Fin m,
      weakAscentAdmissible content word ∧ weakAscentRunCount word = maximum)
