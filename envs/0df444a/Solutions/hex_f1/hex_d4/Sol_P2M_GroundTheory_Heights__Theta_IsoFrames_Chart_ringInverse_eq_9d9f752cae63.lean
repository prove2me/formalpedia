-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_ringInverse_eq_9d9f752cae63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:32:44.470278+00:00
-- url     : https://prove2.me/submissions/883e3fde-8c31-42b2-ad1e-ab7b8fcd8fb0

import Mathlib
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Theorems.hex_90.hex_86.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_ofMulMat_mulMat_c7cbd8fa6eb7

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
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution (z : R ⊗[K] E) (hz : IsUnit z) :
    Ring.inverse z = ofMulMat (mulMat (K := K) (E := E) z)⁻¹ := by
  obtain ⟨u, rfl⟩ := hz
  rw [Ring.inverse_unit]
  have : (mulMat (K := K) (E := E) (u : R ⊗[K] E))⁻¹ = mulMat (K := K) (E := E) (↑u⁻¹ : R ⊗[K] E) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← map_mul, Units.inv_mul, map_one]
  rw [this, ofMulMat_mulMat]
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
