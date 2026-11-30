-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.hessC_base_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:29:30.744325+00:00
-- url     : https://prove2.me/submissions/1c06f560-d837-4054-b726-4065a64ccd5e

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Theorems.hex_35.hex_3b.Thm_ReciprocityTheory_AnForm_P_continuous_hessL
import Theorems.hex_bc.hex_74.Thm_ReciprocityTheory_AnForm_P_hessC_base
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
private theorem hessC_eq_lemma_3 {D : ℕ} (φ : (Fin D → ℂ) → ℝ) (z : Fin D → ℂ) :
    hessC φ z = hessL (fderiv ℝ (fderiv ℝ φ) z) := rfl
end
end ReciprocityTheory.AnForm.P
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (P : LocPot X) (hP : IsPotential A P) (j : Fin A.n) :
    ContinuousOn (fun y => hessC (fun y' => P.φ ((A.chart j).symm y) ((A.chart j).symm y')) y)
      (A.chart j).target := by
  intro y0 hy0
  apply ContinuousAt.continuousWithinAt
  have hSo : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' P.U ((A.chart j).symm y0)) :=
    (A.chart j).isOpen_inter_preimage_symm (P.isOpen_U _)
  have hS : (A.chart j).target ∩ (A.chart j).symm ⁻¹' P.U ((A.chart j).symm y0) ∈ 𝓝 y0 :=
    hSo.mem_nhds ⟨hy0, P.mem_U _⟩
  have hcd : ContDiffAt ℝ ∞ (P.φ ((A.chart j).symm y0) ∘ (A.chart j).symm) y0 :=
    (hP.1 _ j).contDiffAt hS
  have hc : ContinuousAt
      (fun y => fderiv ℝ (fderiv ℝ (P.φ ((A.chart j).symm y0) ∘ (A.chart j).symm)) y) y0 :=
    (((contDiffAt_infty.1 hcd 2).fderiv_right (m := 1) (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))).fderiv_right (m := 0) (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))).continuousAt
  refine (continuous_hessL.continuousAt.comp hc).congr ?_
  filter_upwards [hS] with y hy
  simp only [Function.comp_apply]
  rw [hessC_base A P hP j hy.1 _ hy.2, hessC_eq_lemma_3]
end ReciprocityTheory.AnForm.P
