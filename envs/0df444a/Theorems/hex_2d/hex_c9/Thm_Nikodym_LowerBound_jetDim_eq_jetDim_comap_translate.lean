-- Prove2me | Theorems.hex_2d.hex_c9.Thm_Nikodym_LowerBound_jetDim_eq_jetDim_comap_translate
-- name    : Nikodym.LowerBound.jetDim_eq_jetDim_comap_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:23.268305+00:00
-- url     : https://prove2.me/theorems/2dc981de-b4da-5857-8b17-9434085bb270
-- title:
--   Lower Bound: jet Dim eq jet Dim comap translate
-- statement:
--   Blueprint J02 (auxiliary): the jet dimension of `I` at `x` is the jet dimension of the
--   translated ideal `τₓ⁻¹(I)` at the origin.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L220-L227
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L220-L227

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K)

theorem Nikodym.LowerBound.jetDim_eq_jetDim_comap_translate (r : ℕ) :
    jetDim I x r =
      jetDim (I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K)) 0 r := by sorry
