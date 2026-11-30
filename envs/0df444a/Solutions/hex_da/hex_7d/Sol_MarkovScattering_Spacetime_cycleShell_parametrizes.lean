-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleShell_parametrizes
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:06:22.58114+00:00
-- url     : https://prove2.me/submissions/1ef57dac-7df6-4ca5-a37b-c31a7feed420

import Theorems.hex_06.hex_58.Thm_MarkovScattering_Spacetime_cycleShell_eq
import Theorems.hex_49.hex_79.Thm_MarkovScattering_Spacetime_cycleShell_minkowski
import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime



theorem solution (n : ℕ) (hn : 3 ≤ n) (x : ZMod n) (z : ℝ × ℝ) :
    (∃! η : ℝ, cycleShell n η x = z) ↔ 0 < z.1 ∧ cycleMinkowskiSquare z = 4 := by
  constructor
  · rintro ⟨η, rfl, _⟩
    exact cycleShell_minkowski n hn η x
  · rintro ⟨hE, hmass⟩
    change z.1 ^ 2 - z.2 ^ 2 = 4 at hmass
    have hplus : 0 < z.1 + z.2 := by
      by_contra! h
      have hp : 0 ≤ -(z.1 + z.2) * (z.1 - z.2) := by
        exact mul_nonneg (by linarith only [h]) (by linarith only [hE, h])
      nlinarith only [hp, hmass]
    have hequiv : Real.exp (Real.log ((z.1 + z.2) / 2)) = (z.1 + z.2) / 2 :=
      Real.exp_log (half_pos hplus)
    have hinv : Real.exp (-Real.log ((z.1 + z.2) / 2)) = (z.1 - z.2) / 2 := by
      rw [Real.exp_neg, hequiv]
      field_simp [hplus.ne']
      nlinarith only [hmass]
    refine ⟨Real.log ((z.1 + z.2) / 2), ?_, ?_⟩
    · change cycleShell n (Real.log ((z.1 + z.2) / 2)) x = z
      rw [cycleShell_eq n hn, hequiv, hinv]
      apply Prod.ext <;> dsimp <;> ring
    · intro η hη
      change cycleShell n η x = z at hη
      rw [cycleShell_eq n hn] at hη
      have h1 := congrArg Prod.fst hη
      have h2 := congrArg Prod.snd hη
      change Real.exp η + Real.exp (-η) = z.1 at h1
      change Real.exp η - Real.exp (-η) = z.2 at h2
      apply Real.exp_injective
      rw [hequiv]
      linarith only [h1, h2]
