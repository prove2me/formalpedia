-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_inverse_A_adf54bb946aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:50:21.827545+00:00
-- url     : https://prove2.me/submissions/0d0bb85f-1342-4690-a5bb-fe1bba4671e1

import Mathlib
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Theorems.hex_4a.hex_98.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_mulMat_f12bc1f3e3d7
import Theorems.hex_65.hex_48.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_ofMulMat_d4d488f52934
import Theorems.hex_30.hex_f3.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isUnit_iff_isUnit_det_mulMat_669080301ff4
import Theorems.hex_f1.hex_d4.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_ringInverse_eq_9d9f752cae63
import Theorems.hex_e3.hex_64.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isOpen_units_A_5215cdabf125
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
include hRu hRi
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution (z : R ⊗[K] E) (hz : IsUnit z) : ContinuousAt Ring.inverse z := by
  have hd := (isUnit_iff_isUnit_det_mulMat z).1 hz
  have h1 : ContinuousAt (fun w : R ⊗[K] E ↦ ofMulMat (mulMat (K := K) (E := E) w)⁻¹) z := by
    refine continuous_ofMulMat.continuousAt.comp ?_
    exact (continuousAt_matrix_inv _ (hRi _ hd)).comp continuous_mulMat.continuousAt
  refine h1.congr ?_
  filter_upwards [(isOpen_units_A hRu).mem_nhds hz] with w hw
  exact (ringInverse_eq w hw).symm
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
