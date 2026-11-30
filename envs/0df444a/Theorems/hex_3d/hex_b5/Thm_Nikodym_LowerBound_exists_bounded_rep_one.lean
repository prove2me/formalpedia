-- Prove2me | Theorems.hex_3d.hex_b5.Thm_Nikodym_LowerBound_exists_bounded_rep_one
-- name    : Nikodym.LowerBound.exists_bounded_rep_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:22.849663+00:00
-- url     : https://prove2.me/theorems/3db5cbe7-f15b-5c5e-b4d5-b091508c2259
-- title:
--   Lower Bound: exists bounded rep one
-- statement:
--   Blueprint G01 (level `r = 1`): every polynomial is congruent modulo `J` to a polynomial of
--   total degree at most `d (q - 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L104-L156
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L104-L156

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}

theorem Nikodym.LowerBound.exists_bounded_rep_one (hg : ∀ i, (g i).Monic) (hdeg : ∀ i, (g i).natDegree = q)
    (hq : 1 ≤ q) (f : MvPolynomial (Fin d) K) :
    ∃ f' ∈ restrictTotalDegree (Fin d) K (d * (q - 1)), f - f' ∈ gridIdeal g := by sorry
