-- Prove2me | Theorems.hex_00.hex_76.Thm_Nikodym_LowerBound_totalDegree_Z_sub_X_pow_lt
-- name    : Nikodym.LowerBound.totalDegree_Z_sub_X_pow_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:23.086407+00:00
-- url     : https://prove2.me/theorems/0076dd1f-cbb0-5b3a-ad48-d3fb1c58ac71
-- title:
--   Lower Bound: total Degree Z sub X pow lt
-- statement:
--   Blueprint G01: for monic `g i` of degree `q ≥ 1`, the difference `Z i - X i ^ q` has total
--   degree `< q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L82-L93
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L82-L93

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}

theorem Nikodym.LowerBound.totalDegree_Z_sub_X_pow_lt (hg : ∀ i, (g i).Monic) (hdeg : ∀ i, (g i).natDegree = q)
    (hq : 1 ≤ q) (i : Fin d) : (Z g i - X i ^ q).totalDegree < q := by sorry
