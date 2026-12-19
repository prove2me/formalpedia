-- Prove2me | solution 1 for HotellingEq.claim_14
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:40.24123+00:00
-- url     : https://prove2.me/submissions/64c7f224-0f27-4703-891d-fc049791651f

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

open HotellingEq MeasureTheory

theorem solution (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (S : ℕ → ℝ) (hS : S = (a1After I.Pv I.R m s0 (t - 1)).s)
    (hnh : (a1After I.Pv I.R m s0 (t - 1)).halted = false)
    (k : ℕ) (hk : firstOutside I.R (t - 1) m S = some k) :
    bit I.R (t - 1) ∩ Set.Ico (nextBit (t - 1) (S k) - epsOf t) (nextBit (t - 1) (S k)) = ∅ := by
  obtain _ | u := t
  · omega
  rw [Set.eq_empty_iff_forall_notMem]
  rintro y ⟨⟨_, _, a, rfl⟩, lo, hi⟩
  simp only [Nat.add_sub_cancel, nextBit, epsOf, pow_succ] at lo hi
  have hd : 0 < (2 : ℝ) ^ u := by positivity
  rw [div_lt_div_iff_of_pos_right hd] at hi
  have hai : a < ⌊S k * 2 ^ u⌋ + 1 := by exact_mod_cast hi
  have ha : (a : ℝ) ≤ (⌊S k * 2 ^ u⌋ : ℝ) := by
    exact_mod_cast (show a ≤ ⌊S k * 2 ^ u⌋ by omega)
  push_cast at lo
  field_simp at lo
  linarith
