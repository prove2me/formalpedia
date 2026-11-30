-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_TopDensityChartProof_jac_mul_jac_20a9522e716a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:19:19.362149+00:00
-- url     : https://prove2.me/submissions/9888db03-39cf-4876-916e-5cd865573ba6

import Mathlib
import Definitions.hex_cc.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_c2.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PTopDensityChart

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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.TopDensityChartProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.TopDensityChartProof
theorem _root_.solution (A : FinHolAtlas D U) (j c : Fin A.n) {x : U}
    (hx : x ∈ (A.chart j).source ∩ (A.chart c).source) : jac A j c x * jac A c j x = 1 := by
  have hσ : DifferentiableAt ℂ (A.chart j ∘ (A.chart c).symm) (A.chart c x) :=
    (A.holo c j (A.chart c x) ⟨(A.chart c).map_source hx.2, by
      simp [(A.chart c).left_inv hx.2, hx.1]⟩).differentiableAt
  have hσx : (A.chart j ∘ (A.chart c).symm) (A.chart c x) = A.chart j x := by
    simp [(A.chart c).left_inv hx.2]
  have hτ : DifferentiableAt ℂ (A.chart c ∘ (A.chart j).symm)
      ((A.chart j ∘ (A.chart c).symm) (A.chart c x)) := by
    rw [hσx]
    exact (A.holo j c (A.chart j x) ⟨(A.chart j).map_source hx.1, by
      simp [(A.chart j).left_inv hx.1, hx.2]⟩).differentiableAt
  have heq : (A.chart c ∘ (A.chart j).symm) ∘ (A.chart j ∘ (A.chart c).symm) =ᶠ[𝓝 (A.chart c x)]
      id := by
    have hopen := (A.chart c).isOpen_inter_preimage_symm (A.chart j).open_source
    filter_upwards [hopen.mem_nhds ⟨(A.chart c).map_source hx.2, by
      simp [(A.chart c).left_inv hx.2, hx.1]⟩] with y hy
    simp [(A.chart j).left_inv hy.2, (A.chart c).right_inv hy.1]
  have h1 := fderiv_comp (A.chart c x) hτ hσ
  rw [heq.fderiv_eq, fderiv_id, hσx] at h1
  have h2 := congrArg (fun f : (Fin D → ℂ) →L[ℂ] (Fin D → ℂ) =>
    LinearMap.det (f : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))) h1
  simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at h2
  unfold jac
  rw [← LinearMap.det_comp]
  exact h2.symm
end GroundTheory.Heights₂.Heights.EffectiveHS.TopDensityChartProof
