-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_SwmCone_conjBase_det_mul_det_eq_one_a04743018207
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:31:22.098154+00:00
-- url     : https://prove2.me/submissions/19b1cd0d-40d8-4d56-8bb0-5714123271a8

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Theorems.hex_d4.hex_dd.Thm_GroundTheory_Automorphic_mem_unitaryPoints


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.SwmCone
open MeasureTheory Topology Filter Matrix TensorProduct GroundTheory.Automorphic IsoFrames
open scoped ENNReal NNReal
attribute [local instance] IsoFrames.scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace GroundTheory.Heights₂.Theta.SwmCone
theorem _root_.solution {Q : Matrix ι ι E} (hQ : IsUnit Q.det)
    (h : GL ι (R ⊗[K] E)) (hh : h ∈ unitaryPoints K E Q R) :
    conjBase K E R (h : Matrix ι ι (R ⊗[K] E)).det * (h : Matrix ι ι (R ⊗[K] E)).det = 1 := by
  have hm := congrArg Matrix.det (mem_unitaryPoints.1 hh)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det] at hm
  have hu : IsUnit (Q.map (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E)).det := by
    rw [show Q.map (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E) =
      (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E).toRingHom.mapMatrix Q from rfl,
      ← RingHom.map_det]
    exact hQ.map _
  have hm' : (conjBase K E R (h : Matrix ι ι (R ⊗[K] E)).det * (h : Matrix ι ι (R ⊗[K] E)).det) *
      (Q.map (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E)).det =
      1 * (Q.map (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E)).det := by
    linear_combination hm
  exact hu.mul_right_cancel hm'
end GroundTheory.Heights₂.Theta.SwmCone
