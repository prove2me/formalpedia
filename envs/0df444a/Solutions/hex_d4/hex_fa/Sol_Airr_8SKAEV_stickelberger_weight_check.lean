-- Prove2me | solution 1 for Airr_8SKAEV.stickelberger_weight_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:51:46.956566+00:00
-- url     : https://prove2.me/submissions/4573eb3b-c6ed-4c1f-b875-86ad0f9168d9

import Mathlib
import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (p : Nat) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    let a := (p + 1) / 2
    let b := (p - 1) / 2
    a + b = p ∧ a * a - b * b = p := by
  intro a b
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have h1 : a = k + 1 := by simp only [a]; omega
  have h2 : b = k := by simp only [b]; omega
  rw [h1, h2]
  constructor
  · omega
  · have : (k+1)*(k+1) = k*k + (2*k+1) := by ring
    omega
