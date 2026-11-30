-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.psd_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:49:17.255182+00:00
-- url     : https://prove2.me/submissions/c6897841-f156-4561-8adc-6ccdb39b60db

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
theorem _root_.solution {α : Type} (Z : Finset α) (K : α → α → ℂ) (hK : TB.PSDOn Z K) (c : α → ℝ) :
    TB.PSDOn Z (fun p q => ((c p * c q : ℝ) : ℂ) * K p q) := by
  unfold TB.PSDOn at hK ⊢
  have h := hK.conjTranspose_mul_mul_same (Matrix.diagonal fun p : Z => ((c p : ℝ) : ℂ))
  have e : (Matrix.of fun p q : Z => ((c p * c q : ℝ) : ℂ) * K p q) =
      (Matrix.diagonal fun p : Z => ((c p : ℝ) : ℂ))ᴴ * (Matrix.of fun x y : Z => K x y) *
        Matrix.diagonal fun p : Z => ((c p : ℝ) : ℂ) := by
    ext p q
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [e]
  exact h
end Formalism.FourierDecayAlt.P.Dx1
