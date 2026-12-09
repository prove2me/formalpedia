-- Prove2me | solution 1 for Noba2021.Bridges.discountedStieltjesTranslation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:29:17.404199+00:00
-- url     : https://prove2.me/submissions/a3b96265-8c43-428a-bfe3-8d078190a04f

import Theorems.hex_98.hex_75.Thm_Noba2021_Bridges_stieltjesTranslation
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (s q : ℝ) :
    ∃ B : StieltjesFunction ℝ, (∀ t, B t = A (s+t)) ∧
      (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂A.measure) =
        ENNReal.ofReal (Real.exp (-q*s)) *
          ∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂B.measure := by
  obtain ⟨B,hB,hBm⟩ := Noba2021.Bridges.stieltjesTranslation A s
  refine ⟨B,hB,?_⟩
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  let C := ENNReal.ofReal (Real.exp (-q*s))
  let g (t : ℝ) := ENNReal.ofReal (Real.exp (-q*(s+t)))
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  change (∫⁻ t, f t ∂A.measure) = C * ∫⁻ t, f t ∂B.measure
  calc
    _ = ∫⁻ t, g (t-s) ∂A.measure := by
      apply lintegral_congr_ae
      exact Eventually.of_forall (fun t => by change f t = g (t-s); unfold f g; rw [show s+(t-s)=t by ring])
    _ = ∫⁻ t, g t ∂B.measure := by
      rw [hBm,lintegral_map (g := fun t : ℝ => t-s) hg (measurable_id.sub_const s)]
    _ = _ := by
      rw [← lintegral_const_mul C hf]
      apply lintegral_congr_ae
      exact Eventually.of_forall (fun t => by
        change g t = C*f t
        unfold g C f
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
        congr 2
        ring)
