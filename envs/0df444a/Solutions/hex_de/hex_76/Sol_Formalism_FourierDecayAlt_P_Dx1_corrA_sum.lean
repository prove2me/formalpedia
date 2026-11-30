-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.corrA_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:58.388117+00:00
-- url     : https://prove2.me/submissions/c42409d7-7360-4ed6-8e5f-25a1017fdc77

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_bd.hex_4c.Thm_Formalism_FourierDecayAlt_P_Dx1_corr_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
variable {X : Type} [AddCommGroup X] [Module ℂ X] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {A : Type} [Ring A] [Algebra ℂ A]
  (K : Submodule ℂ X) (res : X →ₗ[ℂ] Y) (φ : A →ₐ[ℂ] Module.End ℂ Y)
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution {ι κ : Type} (s : Finset κ) (M : κ → Matrix ι ι (Op X)) (N : κ → Matrix ι ι A)
    (h : ∀ i ∈ s, CorrA K res φ (M i) (N i)) : CorrA K res φ (∑ i ∈ s, M i) (∑ i ∈ s, N i) := by
  intro x y
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact corr_sum K res φ s _ _ fun i hi => h i hi x y
end Formalism.FourierDecayAlt.P.Dx1
