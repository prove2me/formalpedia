-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_barrier_terminal_moments_from_transform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:20:32.546475+00:00
-- url     : https://prove2.me/submissions/fbf12769-cc63-4f0b-be3c-e569f23d223d

import Theorems.hex_40.hex_de.Thm_LoeffenRenaud2010_Bridges_actual_terminal_esscher_right_derivative
import Theorems.hex_a6.hex_fc.Thm_LoeffenRenaud2010_Bridges_reflected_transform_at_zero
import Theorems.hex_08.hex_04.Thm_LoeffenRenaud2010_Bridges_right_derivative_identified_on_positive_strip
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hτ : Measurable (ruinTime X x D))
    (hY : Measurable (LoeffenRenaud2010.terminalSurplus X x D))
    (hn : ∀ w, ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 D) P)
    (A B ψ : ℝ → ℝ) (wx wb d zA zB m : ℝ)
    (hψ0 : ψ 0 = 0)
    (hψ : HasDerivWithinAt ψ m (Ici 0) 0)
    (hA : HasDerivWithinAt A zA (Ici 0) 0)
    (hB : HasDerivWithinAt B zB (Ici 0) 0)
    (hF : ∀ θ : ℝ, 0 ≤ θ →
      (∫ w, if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-q*(ruinTime X x D w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w) ∂P) =
        A θ - wx*((q-ψ θ)*wb+θ*B θ)/d) :
    (∫ w, LoeffenRenaud2010.discountedTerminal X q x 1 0 D w ∂P) = A 0 - wx*(q*wb)/d ∧
    (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 D w ∂P) =
      zA - wx*((-m)*wb+B 0)/d := by
  let L (θ : ℝ) := ∫ w, if ruinTime X x D w = ⊤ then 0 else
    Real.exp (-q*(ruinTime X x D w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w) ∂P
  obtain ⟨h0,h1⟩ := LoeffenRenaud2010.Bridges.reflected_transform_at_zero A B ψ q wx wb d zA zB m hψ0 hψ hA hB
  have hL : L 0 = ∫ w, LoeffenRenaud2010.discountedTerminal X q x 1 0 D w ∂P := by
    simp [L,LoeffenRenaud2010.discountedTerminal]
  have hLd := LoeffenRenaud2010.Bridges.actual_terminal_esscher_right_derivative X q x hq D hτ hY hn hI
  refine ⟨hL.symm.trans ((hF 0 le_rfl).trans h0),?_⟩
  exact LoeffenRenaud2010.Bridges.right_derivative_identified_on_positive_strip L _ _ _ 1 zero_lt_one
    (fun r hr _ => hF r hr) hLd h1
