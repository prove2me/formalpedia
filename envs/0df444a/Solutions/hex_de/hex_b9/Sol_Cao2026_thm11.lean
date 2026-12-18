-- Prove2me | solution 1 for Cao2026.thm11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:56:24.399744+00:00
-- url     : https://prove2.me/submissions/2b0326cc-1b77-4dde-b963-6959fc4db075

import Theorems.hex_9c.hex_e2.Thm_Cao2026_cor23
import Theorems.hex_44.hex_3e.Thm_Cao2026_thm12

open Cao2026

theorem solution (n : ℕ) (hn : 4 ≤ n) : RDIEP n ≠ SDIEP n := by
  intro heq
  by_cases h : n = 5 ∨ 7 ≤ n
  · obtain ⟨L, hL, hnot⟩ := thm12 n h
    rw [heq] at hL
    obtain ⟨M, hd, hs, hp⟩ := hL
    exact hnot ⟨M, fun _ _ => nonneg_of_mem_doublyStochastic hd, hs, hp⟩
  · obtain ⟨r, rfl⟩ : ∃ r, n = 4 + 2 * r := ⟨(n - 4) / 2, by omega⟩
    obtain ⟨L, hL, hnot⟩ := cor23 r
    exact hnot (heq ▸ hL)
