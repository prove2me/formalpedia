-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.corr_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:39.582383+00:00
-- url     : https://prove2.me/submissions/9d0d9c68-bbdb-477e-bd94-6b9d00696e45

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_3f.hex_b8.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_ap_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add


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
theorem _root_.solution {f g : Op X} {a b : A} (hf : Corr K res φ f a) (hg : Corr K res φ g b) :
    Corr K res φ (f + g) (a + b) := by
  intro x hx
  obtain ⟨f1, f2⟩ := hf x hx
  obtain ⟨g1, g2⟩ := hg x hx
  refine ⟨?_, ?_⟩
  · rw [LZ.ap_add]
    exact K.add_mem f1 g1
  · rw [LZ.ap_add, map_add, f2, g2, map_add, LinearMap.add_apply]
end Formalism.FourierDecayAlt.P.Dx1
