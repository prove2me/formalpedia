-- Prove2me | Theorems.hex_10.hex_4d.Thm_Nikodym_LowerBound_exists_bounded_rep_pow
-- name    : Nikodym.LowerBound.exists_bounded_rep_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:41.394623+00:00
-- url     : https://prove2.me/theorems/104d69ff-6863-586c-b8ee-49edcd5ff669
-- title:
--   Lower Bound: exists bounded rep pow
-- statement:
--   Blueprint G01 (inductive step): every element of `J ^ n` is congruent modulo `J ^ (n + 1)` to
--   a polynomial of total degree at most `q n + d (q - 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L179-L213
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L179-L213

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}

theorem Nikodym.LowerBound.exists_bounded_rep_pow (hg : ∀ i, (g i).Monic) (hdeg : ∀ i, (g i).natDegree = q)
    (hq : 1 ≤ q) (n : ℕ) {j : MvPolynomial (Fin d) K} (hj : j ∈ gridIdeal g ^ n) :
    ∃ j' ∈ restrictTotalDegree (Fin d) K (q * n + d * (q - 1)),
      j - j' ∈ gridIdeal g ^ (n + 1) := by sorry
