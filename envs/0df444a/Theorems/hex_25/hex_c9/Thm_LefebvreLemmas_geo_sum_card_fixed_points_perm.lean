-- Prove2me | Theorems.hex_25.hex_c9.Thm_LefebvreLemmas_geo_sum_card_fixed_points_perm
-- name    : LefebvreLemmas.geo_sum_card_fixed_points_perm
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:02.955216+00:00
-- url     : https://prove2.me/theorems/25c91e90-43ad-59d2-add7-b787568740f1
-- title:
--   Expected fixed points perm
-- statement:
--   For $n\ge1$,
--   $$\sum_{\sigma\in S_n}\#\{i\in[n]:\sigma(i)=i\}=n! ,$$
--   so the expected number of fixed points of a uniformly random permutation of $[n]$ is $1$. (Burnside's lemma for the transitive action of $S_n$ on $[n]$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (consequence of Burnside's lemma).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- The total number of fixed points over all permutations of `Fin n` (`n ≥ 1`) equals `n!`: a uniformly random permutation has on average exactly one fixed point. -/
theorem geo_sum_card_fixed_points_perm (n : ℕ) (hn : 0 < n) :
    ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun i => σ i = i)).card = n.factorial := by
  sorry

end LefebvreLemmas
