-- Prove2me | Theorems.hex_14.hex_b7.Thm_Nikodym_LowerBound_totalDegree_coeffProj_le
-- name    : Nikodym.LowerBound.totalDegree_coeffProj_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:15.651423+00:00
-- url     : https://prove2.me/theorems/14b7136d-2b2e-40c3-8532-0a5d7a3d3d8c
-- title:
--   Lower Bound: total Degree coeff Proj le
-- statement:
--   Blueprint TR0: `coeffProj π` does not increase the total degree.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L136-L143
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L136-L143

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')

theorem Nikodym.LowerBound.totalDegree_coeffProj_le (π : K' →ₗ[K] K) (g' : MvPolynomial (Fin d) K') :
    (coeffProj π g').totalDegree ≤ g'.totalDegree := by sorry
