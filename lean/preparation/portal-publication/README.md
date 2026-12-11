# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp run bound for fixed-content Fubini rankings with weak ascents

## Original statement

    A Fubini ranking on $n\ge 1$ competitors is a word of length $n$ in which each entry is one plus the number of entries strictly smaller than it. A weak-ascent run is a maximal contiguous nondecreasing block. Require the first entries of successive runs to be strictly increasing.
    
    Fix a reduced content $a=(a_1,\ldots,a_m)$ with $m\ge 1$ and $a_i\ge 1$, where $a_i$ is the multiplicity of the $i$-th smallest occupied rank. Set $A_t=\sum_{i=t+1}^m a_i$. Determine the sharp bound on the number of runs. Show that the largest possible count is
    $$
    R(a)=\min\left(\{m\}\cup
    \left\{t-1+\left\lfloor\frac{A_t+1}{2}\right\rfloor : 2\le t\le m\right\}\right).
    $$
    That is, every ranking of the specified kind has at most $R(a)$ runs and some such ranking has exactly $R(a)$ runs. The least integer strictly greater than every run count is therefore $R(a)+1$.

## Source or original work

    Kenny Barrese, Jennifer Elder, Pamela E. Harris, and Anthony Simpson, Enumerating flat Fubini rankings, The Art of Discrete and Applied Mathematics, accepted manuscript (6 May 2026), Section 6, item (5) in the parenthesized future-work list, p. 23. DOI 10.26493/2590-9770.1883.9e1.

## Definitions and assumptions

    The content is fixed as an ordered vector of positive multiplicities. The occupied competition ranks are $q_i=1+\sum_{j<i}a_j$. Relabeling $q_i$ by $i$ is a bijection to words with $a_i$ copies of $i$. This preserves strict descents, which are the run boundaries, and the strict order of run leaders. Lean uses these packed labels, with $i$ represented by the finite index of value $i-1$. For $m=1$ the set of threshold terms is empty and the formula gives $R(a)=1$.
