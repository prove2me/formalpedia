-- Prove2me | Theorems.hex_46.hex_4c.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_quadraticLiteral_globalPrime_weakDifferent
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.quadraticLiteral_globalPrime_weakDifferent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T18:58:33.153417+00:00
-- url     : https://prove2.me/theorems/464c50df-3f37-4734-8c32-edc8cf203278
-- title:
--   F256 Garcia Stichtenoth: quadratic Literal global Prime weak Different
-- statement:
--   A normalized quadratic source parameter gives the weak different at
--   the specified global upper prime. The local place represents the actual
--   height-one contraction, and field generation is ordinary source data.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/QuadraticGlobalDifferent.lean#L22-L61
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/QuadraticGlobalDifferent.lean#L22-L61

import Definitions.hex_9c.hex_51.Def_QEC_Coding_AlgebraicGeometry_Differents_PlaceLocalization
import Definitions.hex_7d.hex_63.Def_QEC_Coding_AlgebraicGeometry_Places_HeightOneOrder
import Definitions.hex_b8.hex_66.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticDifferent
import Definitions.hex_b3.hex_df.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticGlobalDifferent
set_option autoImplicit false
open IntermediateField
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.quadraticLiteral_globalPrime_weakDifferent
    (A B K L : Type*) [CommRing A] [CommRing B]
    [_root_.Field K] [_root_.Field L]
    [IsDomain A] [IsLocalRing A] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]
    [Algebra F256 K] [Algebra F256 L]
    [Algebra B K] [IsFractionRing B K]
    [Algebra K L] [Algebra B L] [IsScalarTower B K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Module.IsTorsionFree B L]
    (P : GlobalPlace F256 K)
    [Algebra P.valuationRing L] [IsScalarTower P.valuationRing K L]
    [FaithfulSMul P.valuationRing L]
    [IsDedekindDomain (integralClosure B L)]
    [Module.IsTorsionFree B (integralClosure B L)]
    [IsDedekindDomain (integralClosure P.valuationRing L)]
    [Module.IsTorsionFree P.valuationRing (integralClosure P.valuationRing L)]
    (H : IsDedekindDomain.HeightOneSpectrum B)
    (hvaluationRing : H.valuationSubringAtPrime K = P.valuationRing)
    (J : Ideal (integralClosure B L)) [J.IsPrime] [J.LiesOver H.asIdeal]
    (a : K) (y : L) (hy : y ^ 2 + y = algebraMap K L a)
    (hdegree : Module.finrank K L = 2) (hgen : K⟮y⟯ = ⊤)
    (ha : P.order a = -1 ∨ 0 ≤ P.order a) :
    multiplicity J (differentIdeal B (integralClosure B L)) =
      2 * (H.asIdeal.ramificationIdx' J - 1) := by sorry
