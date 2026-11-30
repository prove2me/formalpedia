-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.monomialMatrix_eq_hMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:57:53.424317+00:00
-- url     : https://prove2.me/submissions/dd0570ff-70b0-4f8f-a682-50b04c3a52ab

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : Fin m → ℂ) (hσ : ∀ a, σ (σ a) = a) :
    C2.monoP σ d = U.hMat σ d := by
  ext i a
  simp only [C2.monoP, U.hMat, U.wP, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases h : i = σ a
  · rw [if_pos h, if_pos (by rw [h, hσ]), one_mul]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', hσ])), zero_mul]
end Formalism.FourierDecayAlt.P.Dx1
