-- Prove2me | solution 1 for ShiftedSemigroupCore.hypercube_zero_gap_fill
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:04:29.851321+00:00
-- url     : https://prove2.me/submissions/4f89c773-d303-4598-b534-7db64557cecf

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_ef.hex_ea.Thm_ShiftedSemigroupCore_foldl_add_ones
import Theorems.hex_c2.hex_b3.Thm_ShiftedSemigroupCore_geomSpan_identity
import Theorems.hex_21.hex_3d.Thm_ShiftedSemigroupCore_hypercube_base_d_fill

open ShiftedSemigroupCore

theorem solution (m d : Nat) (hd : 2 ≤ d) :
    ∀ k x : Nat, x ≤ (d - 1 + k) * geomSpan d m → InHypercubeSum m d (d - 1 + k) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [Nat.add_zero] at hx
    have hid := geomSpan_identity d (by omega) m
    have hxlt : x < d ^ m := by omega
    simpa using hypercube_base_d_fill d hd m x hxlt
  | succ k ih =>
    intro x hx
    have hmul : (d - 1 + (k + 1)) * geomSpan d m = (d - 1 + k) * geomSpan d m + geomSpan d m := by
      have h := Nat.succ_mul (d - 1 + k) (geomSpan d m)
      simpa [Nat.add_assoc] using h
    by_cases hlow : x ≤ (d - 1 + k) * geomSpan d m
    · rcases ih x hlow with ⟨c, hcle, hcsum⟩
      exact ⟨c, fun j hj => Nat.le_trans (hcle j hj) (by omega), hcsum⟩
    · have hge : geomSpan d m ≤ x := by
        have hpos : 1 ≤ d - 1 + k := by omega
        have h1 : 1 * geomSpan d m ≤ (d - 1 + k) * geomSpan d m := Nat.mul_le_mul_right _ hpos
        rw [Nat.one_mul] at h1
        omega
      have hxsub : x - geomSpan d m ≤ (d - 1 + k) * geomSpan d m := by omega
      rcases ih (x - geomSpan d m) hxsub with ⟨c, hcle, hcsum⟩
      refine ⟨fun j => c j + 1, fun j hj => by dsimp only; have := hcle j hj; omega, ?_⟩
      rw [foldl_add_ones d c m, hcsum]
      omega
