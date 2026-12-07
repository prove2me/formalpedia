-- Prove2me | Theorems.hex_1e.hex_ea.Thm_Kyprianou_Ch10_ProgenyClock_stopped_encoded_law_transports_both_exit_rewards
-- name    : Kyprianou.Ch10.ProgenyClock.stopped_encoded_law_transports_both_exit_rewards
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:50:39.405142+00:00
-- url     : https://prove2.me/theorems/1eeac87f-d0de-5ceb-bfb3-aa2f3608a945
-- title:
--   The stopped path law transports both strict exit rewards
-- statement:
--   Integrate both measurable ordered exit rewards against the common pushforward. Separate almost-sure equalities suffice, without constructing a pathwise coupling.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.stopped_encoded_law_transports_both_exit_rewards {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    (P : Measure Ω) (R : Measure D) (F : Ω → E) (G : D → E)
    (hF : AEMeasurable F P) (hG : AEMeasurable G R) (hLaw : P.map F = R.map G)
    (low upper : E → ℝ≥0∞) (hl : Measurable low) (hu : Measurable upper)
    (discount : ℝ≥0∞ → ℝ≥0∞) (hd : Measurable discount)
    (Yup Ylo : Set Ω) (Xup Xlo : Set D)
    (Ydu Ydl : Ω → ℝ≥0∞) (Xdu Xdl : D → ℝ≥0∞)
    (hY : ∀ᵐ w ∂P,
      (w ∈ Yup ↔ upper (F w) < low (F w)) ∧
      (w ∈ Ylo ↔ low (F w) < upper (F w)) ∧
      (w ∈ Yup → Ydu w = discount (upper (F w))) ∧
      (w ∈ Ylo → Ydl w = discount (low (F w))))
    (hX : ∀ᵐ w ∂R,
      (w ∈ Xup ↔ upper (G w) < low (G w)) ∧
      (w ∈ Xlo ↔ low (G w) < upper (G w)) ∧
      (w ∈ Xup → Xdu w = discount (upper (G w))) ∧
      (w ∈ Xlo → Xdl w = discount (low (G w)))) :
    (∫⁻ w, Yup.indicator Ydu w ∂P) = (∫⁻ w, Xup.indicator Xdu w ∂R) ∧
    (∫⁻ w, Ylo.indicator Ydl w ∂P) = (∫⁻ w, Xlo.indicator Xdl w ∂R) := by sorry
