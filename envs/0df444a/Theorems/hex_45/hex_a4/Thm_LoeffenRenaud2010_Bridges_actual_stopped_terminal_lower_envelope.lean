-- Prove2me | Theorems.hex_45.hex_a4.Thm_LoeffenRenaud2010_Bridges_actual_stopped_terminal_lower_envelope
-- name    : LoeffenRenaud2010.Bridges.actual_stopped_terminal_lower_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:19:16.311497+00:00
-- url     : https://prove2.me/theorems/45a43e59-9088-5ce5-9f27-ef66b6b47074
-- title:
--   The candidate terminal payoff dominates the actual ruin payoff or harmless survival floor
-- statement:
--   At positive ruin, no right dividend is paid; at zero use the exact initial post-payment reserve.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal _root_.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_stopped_terminal_lower_envelope {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ)
    (q S K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K) (f : ℝ → ℝ)
    (hf : ∀ z, S+K*z ≤ f z)
    (x : ℝ) (A : LoeffenRenaud2010.admissible X x D)
    (w : Ω) (T s : ℝ≥0) (hs : s ≤ T)
    (hR : (s:ℝ≥0∞) ≤ ruinTime X x D w)
    (h0 : s = 0 → ruinTime X x D w = 0) :
    let τ := ruinTime X x D w
    let V := Real.exp (-q*(s:ℝ)) *
      f (if s = 0 then x-rightLimit D 0 w else riskProcess X x D s w)
    (if (s:ℝ≥0∞)=τ then LoeffenRenaud2010.discountedTerminal X q x S K D w
     else -|S| *Real.exp (-q*(s:ℝ))) ≤ V := by
  sorry
