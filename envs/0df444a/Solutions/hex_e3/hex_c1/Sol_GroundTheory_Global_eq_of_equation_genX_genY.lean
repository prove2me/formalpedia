-- Prove2me | solution 1 for GroundTheory.Global.eq_of_equation_genX_genY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:14:43.453689+00:00
-- url     : https://prove2.me/submissions/1252a973-91ee-4f27-b956-7c60c7af3bcf

import Mathlib
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_17.hex_24.Def_GroundTheory_GlobalFields_ComplexMultiplication_VariableChangePoints
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_7a.hex_1c.Def_GroundTheory_GlobalFields_ComplexMultiplication_IsogenyDegreeOne
import Theorems.hex_5e.hex_1c.Thm_GroundTheory_Global_eq_zero_of_algebraMap_add_mul_genY
import Theorems.hex_22.hex_95.Thm_GroundTheory_Arith_Abelian_algebraMap_C_functionField
import Theorems.hex_f7.hex_e9.Thm_GroundTheory_Arith_Abelian_genX_eq
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_Arith_Abelian_genY_sq_add
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_77.hex_e4.Thm_GroundTheory_Global_variableChangePoint_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.variableChangePoint_zero



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] (W : WeierstrassCurve F)
namespace GroundTheory.Global
theorem _root_.solution {W' : WeierstrassCurve F}
    (h : (W'.baseChange W.toAffine.FunctionField).toAffine.Equation (genX W) (genY W)) :
    W' = W := by
  have eW := genY_sq_add W
  have eW' := (equation_iff _ _).mp h
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at eW'
  set P : F[X] := -(C (W.a₂ - W'.a₂) * X ^ 2 + C (W.a₄ - W'.a₄) * X + C (W.a₆ - W'.a₆)) with hP
  set Q : F[X] := C (W.a₁ - W'.a₁) * X + C (W.a₃ - W'.a₃) with hQ
  have key : algebraMap F[X] W.toAffine.FunctionField P +
      algebraMap F[X] W.toAffine.FunctionField Q * genY W = 0 := by
    simp only [hP, hQ, map_add, map_mul, map_neg, map_pow, algebraMap_C_functionField, ← genX_eq,
      map_sub]
    linear_combination eW - eW'
  obtain ⟨hP0, hQ0⟩ := eq_zero_of_algebraMap_add_mul_genY W key
  have c2 := congrArg (Polynomial.coeff · 2) hP0
  have c1 := congrArg (Polynomial.coeff · 1) hP0
  have c0 := congrArg (Polynomial.coeff · 0) hP0
  have d1 := congrArg (Polynomial.coeff · 1) hQ0
  have d0 := congrArg (Polynomial.coeff · 0) hQ0
  simp [hP, hQ, coeff_X, coeff_C, coeff_X_pow, -map_sub] at c2 c1 c0 d1 d0
  ext
  · linear_combination -d1
  · linear_combination c2
  · linear_combination -d0
  · linear_combination c1
  · linear_combination c0
end GroundTheory.Global
