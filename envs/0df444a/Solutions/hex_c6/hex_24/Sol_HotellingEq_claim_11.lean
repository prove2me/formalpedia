-- Prove2me | solution 1 for HotellingEq.claim_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:39.072335+00:00
-- url     : https://prove2.me/submissions/2e0469ed-4bc0-4e13-9d6b-13f73583ffec

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

open HotellingEq MeasureTheory

theorem solution (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (S : ℕ → ℝ) (hS : S = (a1After I.Pv I.R m s0 (t - 1)).s)
    (hnh : (a1After I.Pv I.R m s0 (t - 1)).halted = false)
    (hk : firstOutside I.R (t - 1) m S = none) :
    ∀ j ∈ Finset.Icc 1 m, S j ∈ bit I.R (t - 1) := by
  classical
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hj' : j ∈ List.range' 1 m := by rw [List.mem_range'_1]; omega
  unfold firstOutside at hk
  simpa using (List.find?_eq_none.mp hk j hj')
