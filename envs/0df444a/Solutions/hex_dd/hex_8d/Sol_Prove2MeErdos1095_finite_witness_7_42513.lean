-- Prove2me | solution 1 for Prove2MeErdos1095.finite_witness_7_42513
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T20:03:52.48463+00:00
-- url     : https://prove2.me/submissions/843c4d7f-c75d-43b7-9ace-12f912a0b9fa

import Mathlib
import Theorems.hex_cb.hex_36.Thm_Prove2MeErdos1095_finite_witness_7_6355
import Theorems.hex_98.hex_65.Thm_Prove2MeErdos1095_finite_witness_6355_42513


theorem solution (k : ℕ) (hlo : 7 ≤ k) (hhi : k < 42513) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  by_cases h : k < 6355
  · exact Prove2MeErdos1095.finite_witness_7_6355 k hlo h
  · exact Prove2MeErdos1095.finite_witness_6355_42513 k (by omega) hhi
