-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isOpen_units_A_5215cdabf125
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:33:06.084474+00:00
-- url     : https://prove2.me/submissions/e6185213-8393-4349-93ee-38a3197324a9

import Mathlib
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Theorems.hex_4a.hex_98.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_mulMat_f12bc1f3e3d7
import Theorems.hex_30.hex_f3.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isUnit_iff_isUnit_det_mulMat_669080301ff4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open Matrix TensorProduct GroundTheory.Automorphic Topology
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
include hRu
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution : IsOpen {z : R ⊗[K] E | IsUnit z} := by
  have : {z : R ⊗[K] E | IsUnit z} =
      (fun z ↦ (mulMat (K := K) (E := E) z).det) ⁻¹' {r : R | IsUnit r} := by
    ext z
    exact isUnit_iff_isUnit_det_mulMat z
  rw [this]
  exact hRu.preimage (continuous_mulMat.matrix_det)
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
