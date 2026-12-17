-- Prove2me | solution 1 for ChanTomoPT.proposition_2_7
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T19:44:38.085598+00:00
-- url     : https://prove2.me/submissions/c380b5af-dd3b-4b47-b670-c3178ceaf8f2

import Mathlib
import Definitions.hex_59.hex_2e.Def_ChanTomoPT_Comb

open Matrix MeasureTheory
open scoped ComplexOrder

open ChanTomoPT

/-- Counterexample: `n + 1 = 1`, `H_0 = ℂ¹`, `H_1 = ℂ⁰` (`a = 1`, `b = 0`). The index type of
`H_0 ⊗ H_1` is empty, so `X` is the empty matrix. No deterministic `1`-comb exists (the trace
condition would force `0 = 1`), but the right-hand side holds with `Y = 0`. -/
theorem solution : ¬ (∀ (a b : ℕ → ℕ) (n : ℕ)
    (X : Matrix (CombIdx a b (n + 1)) (CombIdx a b (n + 1)) ℂ) (hX : X.PosSemidef),
    IsProbComb a b (n + 1) X ↔
      ∃ Y : Matrix (CombIdx a b n) (CombIdx a b n) ℂ, IsProbComb a b n Y ∧
        (idTensorLast a b n Y - trLastOut a b n X).PosSemidef) := by
  intro h
  have key := h (fun _ => 1) (fun _ => 0) 0 0 PosSemidef.zero
  have hR : ∃ Y : Matrix (CombIdx (fun _ => 1) (fun _ => 0) 0)
      (CombIdx (fun _ => 1) (fun _ => 0) 0) ℂ,
      IsProbComb (fun _ => 1) (fun _ => 0) 0 Y ∧
      (idTensorLast (fun _ => 1) (fun _ => 0) 0 Y -
        trLastOut (fun _ => 1) (fun _ => 0) 0 0).PosSemidef := by
    refine ⟨0, ⟨PosSemidef.zero, 1, ⟨PosSemidef.one, fun _ => 1, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩, by simpa using PosSemidef.one⟩, ?_⟩
    have h0 : idTensorLast (fun _ => 1) (fun _ => 0) 0 0 -
        trLastOut (fun _ => 1) (fun _ => 0) 0 0 = 0 := by
      ext x y
      simp [idTensorLast, trLastOut]
    rw [h0]
    exact PosSemidef.zero
  obtain ⟨_, Z, ⟨_, Ξ, _, hΞ0, hΞ⟩, _⟩ := key.mpr hR
  have hk := hΞ 0 Nat.one_pos (fun j => j.elim0) (fun j => j.elim0) 0 0
  rw [hΞ0] at hk
  simp at hk
