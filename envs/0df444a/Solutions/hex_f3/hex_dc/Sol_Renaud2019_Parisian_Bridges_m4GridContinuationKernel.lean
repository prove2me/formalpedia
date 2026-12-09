-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4GridContinuationKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:43:33.435248+00:00
-- url     : https://prove2.me/submissions/1065cc98-6036-43b8-8023-1346f5957b27

import Theorems.hex_05.hex_f7.Thm_Renaud2019_Parisian_Bridges_m4SingleStepKillingKernel
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Integrating one dividend-free Parisian grid step preserves
measurability and monotonicity of the continuation value. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (h : ℝ≥0)
    (p q : ℝ) (hp : 0 ≤ p) (V : ℝ → ℝ≥0∞) (hV : Monotone V) (hVm : Measurable V) :
    let C (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (z+L.X h ω) ∂P
    Measurable C ∧ Monotone C := by
  letI : IsProbabilityMeasure P := L.isProbability
  dsimp only
  let C (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
    (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (z+L.X h ω) ∂P
  obtain ⟨G,hG,hMon,hEq⟩ := Bridges.m4SingleStepKillingKernel h p q hp V hV hVm
  let X (ω : Ω) := fun t => L.X t ω
  have hX : Measurable X := measurable_pi_lambda _ fun t => (L.adapted t).mono (𝓕.le _) le_rfl
  have hM : Measurable (fun z : ℝ × Ω => G (z.1,X z.2)) :=
    hG.comp (measurable_fst.prodMk (hX.comp measurable_snd))
  have hC (z : ℝ) : C z = ∫⁻ ω, G (z,X ω) ∂P := by
    apply lintegral_congr
    intro ω
    rw [hEq (X ω) (L.rightCont ω) z]
    rfl
  change Measurable C ∧ Monotone C
  refine ⟨?_,?_⟩
  · rw [show C = (fun z => ∫⁻ ω, G (z,X ω) ∂P) from funext hC]
    exact hM.lintegral_prod_right' (ν := P)
  · intro a b hab
    rw [hC,hC]
    exact lintegral_mono fun ω => hMon (X ω) hab
