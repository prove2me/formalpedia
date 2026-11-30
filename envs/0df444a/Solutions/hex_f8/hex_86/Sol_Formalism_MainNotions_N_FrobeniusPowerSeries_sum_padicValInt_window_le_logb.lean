-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.sum_padicValInt_window_le_logb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:42:47.490401+00:00
-- url     : https://prove2.me/submissions/c8e77383-ff16-447a-ba32-5fe5287bcaf8

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Theorems.hex_5e.hex_50.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_sum_padicValNat_window_le
import Theorems.hex_d5.hex_c3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_exists_sum_padicValInt_window_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) [Fact l.Prime] (a : ℤ) (S N : ℕ) (hN : 1 ≤ N)
    (ha : ∀ i ∈ Finset.Ico a (a + S), i ≠ 0 ∧ |i| ≤ (N : ℤ)) :
    ((∑ i ∈ Finset.Ico a (a + S), padicValInt l i : ℕ) : ℝ) ≤
      S / ((l : ℝ) - 1) + Real.logb l N := by
  obtain ⟨m, hmN, heq⟩ := exists_sum_padicValInt_window_eq l a S N ha
  rw [heq]
  have h1 := sum_padicValNat_window_le l m S
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hl1 : (1 : ℝ) < l := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have h2 : Real.logb l ((m + S : ℕ) : ℝ) ≤ Real.logb l N := by
    rcases Nat.eq_zero_or_pos (m + S) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      exact Real.logb_nonneg hl1 (by exact_mod_cast hN)
    · exact Real.logb_le_logb_of_le hl1 (by exact_mod_cast hpos) (by exact_mod_cast hmN)
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
