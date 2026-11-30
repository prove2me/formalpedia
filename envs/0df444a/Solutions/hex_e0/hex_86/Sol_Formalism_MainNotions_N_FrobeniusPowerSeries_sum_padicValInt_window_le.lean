-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.sum_padicValInt_window_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:18.972811+00:00
-- url     : https://prove2.me/submissions/726dc722-40e0-4464-8599-2a650acd8af2

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Theorems.hex_75.hex_96.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_padicValNat_factorial_add_sum
import Theorems.hex_51.hex_37.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_padicValNat_factorial_le_div_sub_one__e77ecab7301d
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
theorem _root_.solution (l : ℕ) [Fact l.Prime] (a : ℤ) (S N : ℕ)
    (ha : ∀ i ∈ Finset.Ico a (a + S), i ≠ 0 ∧ |i| ≤ (N : ℤ)) :
    ((∑ i ∈ Finset.Ico a (a + S), padicValInt l i : ℕ) : ℝ) ≤ N / ((l : ℝ) - 1) := by
  obtain ⟨m, hmN, heq⟩ := exists_sum_padicValInt_window_eq l a S N ha
  rw [heq]
  have h1 := padicValNat_factorial_add_sum l m S
  have h2 := padicValNat_factorial_le_div_sub_one' l (m + S)
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hlR : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have h3n : ∑ j ∈ range S, padicValNat l (m + 1 + j) ≤ padicValNat l (m + S).factorial := by
    omega
  have h3 : ((∑ j ∈ range S, padicValNat l (m + 1 + j) : ℕ) : ℝ) ≤
      (padicValNat l (m + S).factorial : ℝ) := by exact_mod_cast h3n
  have h4 : ((m + S : ℕ) : ℝ) / ((l : ℝ) - 1) ≤ N / ((l : ℝ) - 1) := by
    rw [le_div_iff₀ hlR, div_mul_cancel₀ _ hlR.ne']
    exact_mod_cast hmN
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
