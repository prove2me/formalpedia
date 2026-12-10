-- Prove2me | solution 1 for LeeHildebrand2026.ex1_pricing_feasible
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:24:27.645354+00:00
-- url     : https://prove2.me/submissions/3900c0e2-805a-4221-8797-b79baff6740f

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution :
    PricingFeasible ex1A {2, 3} ∧ PricingFeasible (fun j i => ex1B i j) {2, 3} := by
  refine ⟨⟨1, by decide, ![0, 1, 0, 0], ⟨?_, ?_⟩, ?_⟩, ⟨1, by decide, ![0, 1/2, 0, 1/2], ⟨?_, ?_⟩, ?_⟩⟩
  · intro i; fin_cases i <;> simp
  · simp [Fin.sum_univ_four]
  · intro s hs; simp at hs; rcases hs with rfl | rfl <;> simp [rowPay, ex1A, Fin.sum_univ_four] <;> norm_num
  · intro i; fin_cases i <;> simp
  · simp [Fin.sum_univ_four]; norm_num
  · intro s hs; simp at hs; rcases hs with rfl | rfl <;> simp [rowPay, ex1B, Fin.sum_univ_four] <;> norm_num


