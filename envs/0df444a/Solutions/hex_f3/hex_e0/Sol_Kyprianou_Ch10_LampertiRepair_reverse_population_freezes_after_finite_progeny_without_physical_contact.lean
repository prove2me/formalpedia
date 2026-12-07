-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reverse_population_freezes_after_finite_progeny_without_physical_contact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:27:05.560339+00:00
-- url     : https://prove2.me/submissions/8c2c035a-d613-4410-8317-58d1b896feb0

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_46.hex_db.Thm_Kyprianou_Ch10_Bridges_occupation_inverse_below_total_progeny
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hMeas : Measurable (fun t : Time => Y t w))
    (hBefore : ∀ t : Time, Y t w ≠ 0 ∧ Y t w ≠ ⊤) :
    let A := Clock.occupation Y w
    let L := Progeny.total Y w
    let U (s : Time) := let θ := Clock.inverse A (s : Mass)
      if θ = ⊤ then 0 else Y θ.toNNReal w
    (∀ s : Time, (s : Mass) < L → U s ≠ 0 ∧ U s ≠ ⊤) ∧
    (∀ s : Time, L ≤ (s : Mass) → U s = 0) := by
  let A := Clock.occupation Y w
  let L := Progeny.total Y w
  let U (s : Time) := let θ := Clock.inverse A (s : Mass)
    if θ = ⊤ then 0 else Y θ.toNNReal w
  have hFin (s : Time) : Clock.inverse A (s : Mass) < ⊤ ↔ (s : Mass) < L :=
    Kyprianou.Ch10.Bridges.occupation_inverse_below_total_progeny
      Y w (hMeas.comp measurable_real_toNNReal) s
  constructor
  · intro s hs
    change U s ≠ 0 ∧ U s ≠ ⊤
    have H := hBefore (Clock.inverse A (s : Mass)).toNNReal
    simpa only [U,(hFin s |>.mpr hs).ne,if_false] using H
  · intro s hs
    change U s = 0
    have H : Clock.inverse A (s : Mass) = ⊤ := top_unique (not_lt.mp fun H => (hFin s |>.mp H).not_ge hs)
    simp only [U,H,if_true]
