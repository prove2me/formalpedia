-- Prove2me | solution 1 for GlobalTheory.ParamSchwartz.hasFDerivAt_integral_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:29.869219+00:00
-- url     : https://prove2.me/submissions/7682df59-8931-40c4-8b11-7830948a4060

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ParamSchwartz
variable {Ω E F' : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
namespace GlobalTheory.ParamSchwartz
theorem _root_.solution (g : Ω → E → F') (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hmeas : ∀ (n : ℕ) y, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (g t) y) μ)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Integrable (b n) μ)
    (hbd : ∀ n t y, ‖iteratedFDeriv ℝ n (g t) y‖ ≤ b n t) (k : ℕ) (y₀ : E) :
    HasFDerivAt (fun y => ∫ t, iteratedFDeriv ℝ k (g t) y ∂μ)
      (∫ t, continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F'
        (iteratedFDeriv ℝ (k + 1) (g t) y₀) ∂μ) y₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := b (k + 1))
    (F' := fun y t => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F'
      (iteratedFDeriv ℝ (k + 1) (g t) y)) Filter.univ_mem
    (Eventually.of_forall fun y => hmeas k y)
    ((hb k).mono' (hmeas k y₀) (ae_of_all _ fun t => hbd k t y₀))
    ((LinearIsometryEquiv.continuous _).comp_aestronglyMeasurable (hmeas (k + 1) y₀)) ?_ (hb (k + 1)) ?_
  · refine ae_of_all _ fun t y _ => ?_
    rw [LinearIsometryEquiv.norm_map]
    exact hbd (k + 1) t y
  · refine ae_of_all _ fun t y _ => ?_
    have hd : Differentiable ℝ (iteratedFDeriv ℝ k (g t)) :=
      (hg t).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    have := (hd y).hasFDerivAt
    simpa [iteratedFDeriv_succ_eq_comp_left] using this
end GlobalTheory.ParamSchwartz
