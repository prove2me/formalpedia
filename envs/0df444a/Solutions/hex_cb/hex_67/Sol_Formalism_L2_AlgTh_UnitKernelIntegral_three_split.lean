-- Prove2me | solution 1 for Formalism.L2.AlgTh.UnitKernelIntegral.three_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:54.715154+00:00
-- url     : https://prove2.me/submissions/10ef9b89-b05a-4373-ba8b-84fe9fbd98bb

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_90.hex_24.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_UnitKer
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.UnitKernelIntegral
open PowerSeries
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL ptOf px py GaussOne IntS)
open Formalism.L2.Th1.A (logSer expSer wpReg xS)
open Formalism.L2.Th1.C (IntPS IntMv LG Cong mvExp mulBy EndInt PhNormAt IsEndoZ)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.L2.Th1.Top.CalcPAux
open Formalism.G (unitBall)
variable {p : ℕ} [Fact p.Prime] {dK : ℕ} (ι : ℂ ≃+* ℂ_[p])
namespace Formalism.L2.AlgTh.UnitKernelIntegral
theorem _root_.solution (hpd : ¬ (3 : ℤ) ∣ (dK : ℤ)) (hmod : dK % 4 = 3) {m n : ℤ}
    (hN : (3 : ℤ) ∣ normInt dK m n) (hmn : ¬ ((3 : ℤ) ∣ m ∧ (3 : ℤ) ∣ n)) :
    (3 : ℤ) ∣ ((dK : ℤ) + 1) / 4 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (dK : ℤ) + 1 = 4 * k := ⟨((dK : ℤ) + 1) / 4, by omega⟩
  have hdiv : ((dK : ℤ) + 1) / 4 = k := by omega
  have hd : (dK : ℤ) = 4 * k - 1 := by omega
  unfold normInt at hN
  rw [hdiv] at hN ⊢
  rw [hd] at hpd
  have e : ∀ x : ℤ, (3 : ℤ) ∣ x ↔ ((x : ZMod 3) = 0) := fun x => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [e] at hN hpd ⊢
  rw [e, e] at hmn
  push_cast at hN hpd hmn
  have key : ∀ a b c : ZMod 3, a ^ 2 + a * b + b ^ 2 * c = 0 → ¬ (4 * c - 1 = 0) →
      ¬ (a = 0 ∧ b = 0) → c = 0 := by decide
  exact key _ _ _ hN hpd hmn
end Formalism.L2.AlgTh.UnitKernelIntegral
