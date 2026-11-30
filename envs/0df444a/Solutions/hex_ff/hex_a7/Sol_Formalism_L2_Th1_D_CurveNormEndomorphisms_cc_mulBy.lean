-- Prove2me | solution 1 for Formalism.L2.Th1.D.CurveNormEndomorphisms.cc_mulBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:54:37.56144+00:00
-- url     : https://prove2.me/submissions/2e67a925-0b80-4365-a194-0bb649281bf9

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
open Formalism.L2.Th1.D.CurveNormEndomorphisms
namespace Formalism.L2.Th1.D.CurveNormEndomorphisms
theorem _root_.solution {K : Type} [Field K] [CharZero K] (g2 g3 α : K) :
    PowerSeries.constantCoeff
      (Formalism.L2.Th1.C.mulBy (logSer (shortW g2 g3)) (expSer (shortW g2 g3)) α) = 0 := by
  have hLP := (Formalism.L2.Th1.C.curveFrame K ⊤ (shortW g2 g3) (by simp [Formalism.L2.Th1.C.CoeffIn])).1
  have hcl : PowerSeries.constantCoeff (PowerSeries.C α * logSer (shortW g2 g3)) = 0 := by
    rw [map_mul, hLP.1, mul_zero]
  unfold Formalism.L2.Th1.C.mulBy
  exact PowerSeries.constantCoeff_subst_eq_zero hcl _ hLP.2.2.1
end Formalism.L2.Th1.D.CurveNormEndomorphisms
