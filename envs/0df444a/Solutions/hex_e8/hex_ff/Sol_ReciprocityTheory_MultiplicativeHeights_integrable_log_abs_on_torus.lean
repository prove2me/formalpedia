-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.integrable_log_abs_on_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:08:50.482539+00:00
-- url     : https://prove2.me/submissions/546a7e74-14e2-4356-ba36-9e93fb7650c5

import Definitions.hex_bc.hex_99.Def_ReciprocityTheory_SemistableReduction_TorusMeanC
import Definitions.hex_80.hex_7f.Def_ReciprocityTheory_SemistableReduction_TorusMeanD
import Theorems.hex_25.hex_00.Thm_ReciprocityTheory_MultiplicativeHeights_slice_abs_integral_le
import Theorems.hex_ec.hex_93.Thm_ReciprocityTheory_MultiplicativeHeights_eval_const_of_vars_empty
import Theorems.hex_f1.hex_e7.Thm_ReciprocityTheory_MultiplicativeHeights_integrableOn_log_circ
import Theorems.hex_b1.hex_03.Thm_ReciprocityTheory_MultiplicativeHeights_measurable_tmLog
import Theorems.hex_74.hex_9e.Thm_ReciprocityTheory_MultiplicativeHeights_measurable_tmUpd
import Theorems.hex_27.hex_e2.Thm_ReciprocityTheory_MultiplicativeHeights_tmLog_update
import Theorems.hex_86.hex_f6.Thm_ReciprocityTheory_MultiplicativeHeights_tm_integrable_comp
import Theorems.hex_63.hex_9b.Thm_ReciprocityTheory_MultiplicativeHeights_vars_coeffIn_subset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Real Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution (S : Finset ι) :
    ∀ f : MvPolynomial ι ℂ, f.vars ⊆ S → Integrable (tmLog f) (torusProb ι) := by
  induction S using Finset.induction_on with
  | empty =>
    intro f hS
    have : tmLog f = fun _ => Real.log ‖MvPolynomial.constantCoeff f‖ := by
      funext θ; simp [tmLog, eval_const_of_vars_empty f hS]
    rw [this]; exact integrable_const _
  | insert i S' hi ih =>
    intro f hS
    have hsub : ∀ k, (coeffIn i k f).vars ⊆ S' := by
      intro k j hj
      have h1 := vars_coeffIn_subset i k f hj
      rw [Finset.mem_erase] at h1
      have h2 := hS h1.2
      rw [Finset.mem_insert] at h2
      exact h2.resolve_left h1.1
    have hmeas : AEStronglyMeasurable (tmLog f ∘ tmUpd i) ((torusProb ι).prod unitIntervalMeasure) :=
      ((measurable_tmLog f).comp (measurable_tmUpd i)).aestronglyMeasurable
    rw [← tm_integrable_comp i (measurable_tmLog f).aestronglyMeasurable,
      integrable_prod_iff hmeas]
    refine ⟨Filter.Eventually.of_forall fun θ => ?_, ?_⟩
    · show Integrable (fun t => tmLog f (update θ i t)) unitIntervalMeasure
      simp_rw [tmLog_update]
      exact integrableOn_log_circ _
    · have hG : Integrable (fun θ => 2 * posLog (∑ s ∈ f.support, ‖f.coeff s‖) +
          ∑ k ∈ Finset.range (f.support.sup (fun s => s i) + 1), |tmLog (coeffIn i k f) θ|)
          (torusProb ι) :=
        (integrable_const _).add (integrable_finsetSum _ fun k _ => (ih _ (hsub k)).abs)
      refine hG.mono' hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact slice_abs_integral_le f i θ
end ReciprocityTheory.MultiplicativeHeights
