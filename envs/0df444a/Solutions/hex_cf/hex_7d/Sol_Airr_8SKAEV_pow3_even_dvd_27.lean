-- Prove2me | solution 1 for Airr_8SKAEV.pow3_even_dvd_27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:50:42.206484+00:00
-- url     : https://prove2.me/submissions/2583c6d4-460f-498e-92a7-b72483bbfcaa

import Mathlib
import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 2) : 27 ∣ 3 ^ (2 * s) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s-2, by omega⟩
  exact ⟨3 * 3 ^ (2*k), by ring⟩
