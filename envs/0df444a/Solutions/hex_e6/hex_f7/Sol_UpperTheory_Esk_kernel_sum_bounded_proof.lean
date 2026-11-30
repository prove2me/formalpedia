-- Prove2me | solution 1 for UpperTheory.Esk.kernel_sum_bounded_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:44.764165+00:00
-- url     : https://prove2.me/submissions/6110aef8-ffa4-413b-9ff3-2001602f4bc2

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_04.hex_4c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSumBoundedProof
import Theorems.hex_53.hex_f9.Thm_UpperTheory_Esk_KernelSumBound_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.KernelTermsInvariantBounded → UpperTheory.Esk.E0d → UpperTheory.Esk.KapSum → UpperTheory.Esk.E2 := by
  intro h0c h0d hks F I Gf ι _ _ _ _ D k a hyp
  obtain ⟨-, -, -, ⟨C₀, hC₀⟩, hsupp, -⟩ := h0c F I Gf ι D k a hyp
  obtain ⟨c₀, hc₀, hmink⟩ := hyp.ax.mink
  obtain ⟨C, hC⟩ := hks F I Gf D hyp.ax k hyp.four c₀ hc₀
  obtain ⟨-, -, -, -, -, -, -, -, hT, -, -⟩ := h0d F I Gf D hyp.ax
  have key : ∀ T : ℝ, ∀ y ∈ D.abelian₂ T, ∑' γ : UpperTheory.Esk.PG F, ‖D.kk k a γ y‖ₑ ≤
      Fintype.card ι * (ENNReal.ofReal C₀ * ENNReal.ofReal (max C 0 * (1 + T))) := by
    intro T y hy
    obtain ⟨s, hs, hcs⟩ := hmink y.2 (D.rep y.1)
    have hpos : 0 < D.HtY s y := lt_of_lt_of_le hc₀ hcs
    have hle : D.HtY s y ≤ T := hy s hs
    refine UpperTheory.Esk.KernelSumBound.bound D k a C₀ hC₀ hsupp y (max C 0 * (1 + T)) fun ω' => ?_
    refine (hC y s hs hcs ω' y.2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_max_left C 0) (by linarith) (by linarith) (le_max_right C 0)
  refine ⟨fun y => ?_, fun T => ⟨Fintype.card ι * (C₀.toNNReal * (max C 0 * (1 + T)).toNNReal), fun y hy => ?_⟩⟩
  · obtain ⟨T₀, hT₀⟩ := hT y
    have hfin : ∑' γ : UpperTheory.Esk.PG F, ‖D.kk k a γ y‖ₑ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) (key T₀ y (hT₀ T₀ le_rfl))
    exact (ENNReal.summable_toReal hfin).congr fun γ => toReal_enorm _
  · refine (key T y hy).trans (le_of_eq ?_)
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
    all_goals rfl
end UpperTheory.Esk
