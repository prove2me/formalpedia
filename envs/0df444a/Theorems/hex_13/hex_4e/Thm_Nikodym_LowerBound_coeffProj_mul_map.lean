-- Prove2me | Theorems.hex_13.hex_4e.Thm_Nikodym_LowerBound_coeffProj_mul_map
-- name    : Nikodym.LowerBound.coeffProj_mul_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:04.785875+00:00
-- url     : https://prove2.me/theorems/134e0696-c566-5ecc-8e19-a67943ef2293
-- title:
--   Lower Bound: coeff Proj mul map
-- statement:
--   Blueprint TR0: `coeffProj π (g' * ι f) = coeffProj π g' * f`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L107-L110
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L107-L110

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

theorem Nikodym.LowerBound.coeffProj_mul_map (π : K' →ₗ[K] K) (g' : MvPolynomial (Fin d) K')
    (f : MvPolynomial (Fin d) K) :
    coeffProj π (g' * ι f) = coeffProj π g' * f := by sorry
