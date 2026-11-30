-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_jac_comp_analyticAt_18b3e4768b8e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:05:17.686699+00:00
-- url     : https://prove2.me/submissions/4127e990-65e3-4911-9842-76c4a161b165

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_1c.hex_13.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_det_fin_one_4978b9db05fa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution (A : FinHolAtlas 1 U) (j k i : Fin A.n) {y : Fin 1 → ℂ}
    (hy : y ∈ (A.chart i).target) (hj : (A.chart i).symm y ∈ (A.chart j).source)
    (hk : (A.chart i).symm y ∈ (A.chart k).source) :
    AnalyticAt ℂ (fun y => jac A j k ((A.chart i).symm y)) y := by
  have hτ : AnalyticAt ℂ (A.chart j ∘ (A.chart i).symm) y := A.holo i j y ⟨hy, hj⟩
  have hmem : (A.chart j ∘ (A.chart i).symm) y ∈
      (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart k).source := by
    refine ⟨(A.chart j).map_source hj, ?_⟩
    simp only [Set.mem_preimage, Function.comp_apply, (A.chart j).left_inv hj]
    exact hk
  have hd : AnalyticAt ℂ (fderiv ℂ (A.chart k ∘ (A.chart j).symm))
      ((A.chart j ∘ (A.chart i).symm) y) := (A.holo j k _ hmem).fderiv
  have hev : AnalyticAt ℂ (fun L : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) => L (fun _ => 1) 0)
      (fderiv ℂ (A.chart k ∘ (A.chart j).symm) ((A.chart j ∘ (A.chart i).symm) y)) :=
    (((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ)).comp
      (ContinuousLinearMap.apply ℂ (Fin 1 → ℂ) (fun _ : Fin 1 => (1 : ℂ)) :
        ((Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) →L[ℂ] (Fin 1 → ℂ))).analyticAt _
  have := hev.comp_of_eq (hd.comp hτ) rfl
  refine this.congr (Filter.Eventually.of_forall fun y' => ?_)
  simp [jac, det_fin_one]
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
