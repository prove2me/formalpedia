-- Prove2me | Theorems.hex_1f.hex_3a.Thm_LefebvreLemmas_comb_sum_choose_mul_choose_add_eq
-- name    : LefebvreLemmas.comb_sum_choose_mul_choose_add_eq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:24.941723+00:00
-- url     : https://prove2.me/theorems/1f3af635-f66d-5787-808b-4a2bdcceff5a
-- title:
--   Vandermonde shift
-- statement:
--   For all $m,n,r \in \mathbb{N}$, $\displaystyle \sum_{k=0}^{m}\binom{m}{k}\binom{n}{k+r} = \binom{m+n}{m+r}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore
--   Classical: a form of Vandermonde's convolution (Graham, Knuth, Patashnik, Concrete Mathematics, section 5.1).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_sum_choose_mul_choose_add_eq (m n r : ℕ) :
    ∑ k ∈ Finset.range (m + 1), m.choose k * n.choose (k + r) = (m + n).choose (m + r) := by sorry
end LefebvreLemmas
