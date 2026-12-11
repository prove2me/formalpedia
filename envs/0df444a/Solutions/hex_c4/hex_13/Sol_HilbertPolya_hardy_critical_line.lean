-- Prove2me | solution 1 for HilbertPolya.hardy_critical_line
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:50:50.333863+00:00
-- url     : https://prove2.me/submissions/938c8703-bdf5-435c-823c-feb2074a3205

import Mathlib
import Theorems.hex_a2.hex_85.Thm_AlpoegeClaudeRH_EveryCharacter
import Theorems.hex_10.hex_f3.Thm_AlpoegeClaudeRH_RH_from_EveryCharacter
import Theorems.hex_f4.hex_77.Thm_HilbertPolya_zeros_unbounded

theorem solution :
    Set.Infinite {γ : ℝ | riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0} := by
  have RH := AlpoegeClaudeRH.RH_from_EveryCharacter AlpoegeClaudeRH.EveryCharacter
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨s, hz, h0, h1, him⟩ := HilbertPolya.zeros_unbounded M
  have hre := RH s h0 h1 hz
  have hs : s = (1 / 2 : ℂ) + (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  have hmem : s.im ∈ {γ : ℝ | riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0} := by
    simp only [Set.mem_ofPred_eq]
    rw [← hs]
    exact hz
  exact absurd (hM hmem) (not_le.mpr him)
