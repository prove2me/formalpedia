-- Prove2me | solution 1 for GlobalTheory.PoincareGrowth.levi_sum_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:47.008906+00:00
-- url     : https://prove2.me/submissions/5e6f92d3-946e-43b9-ac07-289c3a3344f5

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormulaStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormTwoSidedBound
import Theorems.hex_ae.hex_15.Thm_GlobalTheory_PoincareGrowth_fderiv_sum_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.PoincareGrowth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.PoincareGrowth
theorem _root_.solution {ι κ : Type} [Fintype ι] [Fintype κ] (g : κ → (ι → ℂ) → ℝ) (a : ℝ)
    (z w : ι → ℂ) (hg : ∀ i, ContDiffAt ℝ 2 (g i) z) :
    levi (fun y => ∑ i, g i y - a) z w = ∑ i, levi (g i) z w := by
  have hdiff : ∀ᶠ y in 𝓝 z, ∀ i, DifferentiableAt ℝ (g i) y :=
    Filter.eventually_all.2 fun i => ((hg i).eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by norm_num)
  have hev : fderiv ℝ (fun y => ∑ i, g i y - a) =ᶠ[𝓝 z] fun y => ∑ i, fderiv ℝ (g i) y := by
    filter_upwards [hdiff] with y hy
    exact fderiv_sum_sub g a y hy
  have hd : ∀ i, DifferentiableAt ℝ (fderiv ℝ (g i)) z := fun i =>
    ((hg i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : fderiv ℝ (fun y => ∑ i, fderiv ℝ (g i) y) z = ∑ i, fderiv ℝ (fderiv ℝ (g i)) z :=
    by
      have h := (HasFDerivAt.sum (u := Finset.univ) (fun i _ => (hd i).hasFDerivAt)).fderiv
      have hfun : (fun y => ∑ i, fderiv ℝ (g i) y) = ∑ i, fderiv ℝ (g i) := by
        funext y; simp [Finset.sum_apply]
      rw [hfun]; exact h
  unfold levi
  rw [hev.fderiv_eq, h2]
  simp only [ContinuousLinearMap.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
end GlobalTheory.PoincareGrowth
