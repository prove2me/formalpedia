-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:56:04.34481+00:00
-- url     : https://prove2.me/submissions/837c615d-8b03-44a6-bf58-f477cb596e00

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_d6.hex_28.Thm_P2M_GroundTheory_Heights__Heights_isFiniteProjection_tailProj_aac71c998a6b
import Theorems.hex_04.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_affChartIdeal_isPrime_e97b55720b59
import Theorems.hex_30.hex_96.Thm_P2M_GroundTheory_Heights__Heights_affChartIdeal_dim_9f6bd582094f
import Theorems.hex_7b.hex_80.Thm_P2M_GroundTheory_Heights__Heights_chartDens_affChartIdeal_109a99e6cca1
import Theorems.hex_47.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_chartAbsDens_affChartIdeal_8edccaed0603
import Theorems.hex_a9.hex_52.Thm_P2M_GroundTheory_Heights__Heights_integral_fsChartDens_11b252031971
import Theorems.hex_bf.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_integrable_fsChartDens_f33b6c616d35
import Theorems.hex_10.hex_30.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_9edef7b9195d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace PlaneSliceMass
theorem _root_.solution (h₁ : IntegralIndep.Statement) : PlaneSliceMass.Statement := by
  intro e
  have hex : ∃ A : Matrix (Fin e) (Fin (e + 1)) ℂ, IsFiniteProjection (affChartIdeal e) A :=
    ⟨_, isFiniteProjection_tailProj e⟩
  show varInt (affChartIdeal e) e _ _ = 1
  unfold varInt
  rw [dif_pos hex]
  have habs : Integrable (chartAbsDens (affChartIdeal e) (tailProj e) (fun _ => 1)
      fun _ x => Real.log ((HermNorm.std (e + 1)).dualNorm x)) := by
    rw [funext chartAbsDens_affChartIdeal]
    exact integrable_fsChartDens e
  obtain ⟨-, heq⟩ := h₁ (e + 1) e _ (tailProj e) hex.choose _ _ (affChartIdeal_isPrime e)
    (affChartIdeal_dim e) (isFiniteProjection_tailProj e) hex.choose_spec measurable_const
    (fun _ => smoothNear_log_dualNorm e) habs
  rw [← heq, chartInt, funext chartDens_affChartIdeal, integral_fsChartDens]
end PlaneSliceMass
end GroundTheory.Heights₂.Heights
