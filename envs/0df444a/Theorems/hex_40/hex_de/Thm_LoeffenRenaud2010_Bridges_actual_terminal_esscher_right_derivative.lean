-- Prove2me | Theorems.hex_40.hex_de.Thm_LoeffenRenaud2010_Bridges_actual_terminal_esscher_right_derivative
-- name    : LoeffenRenaud2010.Bridges.actual_terminal_esscher_right_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:55:52.72884+00:00
-- url     : https://prove2.me/theorems/40defbe6-e607-5eff-ae64-25ee77dcffbf
-- title:
--   Right derivative of the actual terminal transform gives the signed discounted reserve
-- statement:
--   Weight the nonpositive finite stopped reserve by the discount factor, with zero weight on infinite exit.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_5a.hex_fe.Thm_LoeffenRenaud2010_Bridges_weighted_nonpositive_laplace_right_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_terminal_esscher_right_derivative {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hτ : Measurable (ruinTime X x D))
    (hY : Measurable (LoeffenRenaud2010.terminalSurplus X x D))
    (hneg : ∀ w, ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 D) P) :
    HasDerivWithinAt
      (fun θ : ℝ => ∫ w, if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-q*(ruinTime X x D w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w) ∂P)
      (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 D w ∂P) (Ici 0) 0 := by
  sorry
