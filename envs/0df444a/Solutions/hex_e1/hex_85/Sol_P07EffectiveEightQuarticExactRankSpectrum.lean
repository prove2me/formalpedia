-- Prove2me | solution 1 for P07EffectiveEightQuarticExactRankSpectrum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T19:32:51.159373+00:00
-- url     : https://prove2.me/submissions/278a752f-d258-4d5a-a465-44bba67f7440

import Theorems.hex_24.hex_2e.Thm_P07EffectiveEightMinimumQuarticMultiplicationRankThirty
import Theorems.hex_ad.hex_9b.Thm_P07EffectiveEightQuarticRankSpectrumInclusion
import Theorems.hex_36.hex_65.Thm_P07FinsetEffectiveEightRankThirtyTwo
import Theorems.hex_86.hex_38.Thm_P07FinsetEffectiveEightRankThirtyFour
import Theorems.hex_d6.hex_e9.Thm_P07FinsetEffectiveEightRankThirtySix
import Theorems.hex_91.hex_53.Thm_P07FinsetEffectiveEightRankThirtyEight
import Theorems.hex_e7.hex_06.Thm_P07FinsetEffectiveEightRankForty
import Theorems.hex_81.hex_5e.Thm_P07FinsetEffectiveEightRankFortyTwo
import Theorems.hex_9f.hex_7d.Thm_P07FinsetEffectiveEightRankFortyFour
import Theorems.hex_b3.hex_03.Thm_P07FinsetEffectiveEightRankFortySix

set_option autoImplicit false

theorem solution (r : ℕ) :
    (∃ f : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2)
        (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 ∧
      (P07GlobalUpper.multiplication f).rank = r) ↔
    r = 30 ∨ r = 32 ∨ r = 34 ∨ r = 36 ∨ r = 38 ∨
      r = 40 ∨ r = 42 ∨ r = 44 ∨ r = 46 := by
  constructor
  · rintro ⟨f, heff, rfl⟩
    exact P07EffectiveEightQuarticRankSpectrumInclusion f heff
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h <;> subst r
    · exact P07EffectiveEightMinimumQuarticMultiplicationRankThirty.2
    · exact P07FinsetEffectiveEightRankThirtyTwo
    · exact P07FinsetEffectiveEightRankThirtyFour
    · exact P07FinsetEffectiveEightRankThirtySix
    · exact P07FinsetEffectiveEightRankThirtyEight
    · exact P07FinsetEffectiveEightRankForty
    · exact P07FinsetEffectiveEightRankFortyTwo
    · exact P07FinsetEffectiveEightRankFortyFour
    · exact P07FinsetEffectiveEightRankFortySix

#print axioms solution
