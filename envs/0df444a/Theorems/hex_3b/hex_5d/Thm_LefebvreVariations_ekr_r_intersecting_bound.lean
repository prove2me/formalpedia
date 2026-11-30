-- Prove2me | Theorems.hex_3b.hex_5d.Thm_LefebvreVariations_ekr_r_intersecting_bound
-- name    : LefebvreVariations.ekr_r_intersecting_bound
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:50:34.084422+00:00
-- url     : https://prove2.me/theorems/3b5dc813-f701-46c7-9fda-dd82b566b636
-- title:
--   Lefebvre's variations, No. 347 — on a theme by Erdős, Ko and Rado: an r-intersecting family of k-subsets of an n-set has at most C(n-r,k-r) members for large n
-- statement:
--   Fix integers $1\le r\le k$. There is $n_0$ such that for every $n>n_0$ the following holds: if $\mathcal F$ is a family of $k$-element subsets of $\{1,\dots,n\}$ any two of which share at least $r$ elements, then
--   $$
--   |\mathcal F|\ \le\ \binom{n-r}{k-r}.
--   $$
--
--   For $r=1$ this is the Erdős–Ko–Rado theorem, and for general $r$ it is the large-$n$ form of the exact bound for $r$-intersecting families (Erdős–Ko–Rado, Frankl, Wilson; the bound is known to hold for $n\ge (r+1)(k-r+1)$ and to fail below that threshold). The right-hand side is the size of the family of all $k$-sets containing a fixed $r$-set. The statement here is the size bound only; the description of the extremal families is not part of it.
--
--   **Formalization Note** Families are `Finset (Finset (Fin n))` contained in `powersetCard k univ`; the intersection condition is `r ≤ #(A ∩ B)` for all `A, B ∈ 𝓕` (including `A = B`, which is harmless since `r ≤ k`). The threshold `n₀` is existentially quantified and may depend on `k` and `r`; `n - r` is natural subtraction and is a genuine difference since `n > n₀` may be taken `≥ k`.
--
--   **Why this is a variation.** This varies LinearPathTuran.Exact.ekr_r_intersecting on the platform, an open theorem with a bound and a uniqueness clause. It keeps only the first conjunct, the size bound |F| <= C(n-r,k-r) for large n; the parent also asserts that equality holds exactly for the full r-star, which is omitted here. The statement is the classical bound for r-intersecting families (Erdos-Ko-Rado, Frankl, Wilson); the parent's source sentence and the threshold (r+1)(k-r+1) were read, and the formal hypotheses are the parent's own.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   R. M. Wilson, The exact bound in the Erdos-Ko-Rado theorem, Combinatorica 4 (1984), 247-257, for the full range n >= (r+1)(k-r+1) (bound) and n > (r+1)(k-r+1) (uniqueness); P. Frankl (1978) for large r; Erdos, Ko and Rado, Quart. J. Math. Oxford 12 (1961), 313-320 (case r=1 and large n). All cited from memory, page numbers not checked. Parent: Furedi, Jiang and Seiver, arXiv:1108.1247, Section 5, as quoted in the platform's parent statement.

import Mathlib

namespace LefebvreVariations

open Finset

/-- Size bound in the `r`-intersecting Erdős–Ko–Rado theorem for large `n`: a family of `k`-subsets
of `[n]` in which any two members share at least `r` elements has at most `C(n - r, k - r)` members.
The characterisation of the extremal families is not stated here. -/
theorem ekr_r_intersecting_bound (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ 𝓕 : Finset (Finset (Fin n)),
      𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k →
      (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, r ≤ #(A ∩ B)) →
      #𝓕 ≤ (n - r).choose (k - r) := by
  sorry

end LefebvreVariations
