-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.exists_sum_padicValInt_window_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:22:02.378714+00:00
-- url     : https://prove2.me/submissions/d9045bc8-8ef7-46aa-b24e-c76b17fa3655

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset
private theorem sum_Ico_int_eq_sum_range_add (a : ℤ) (S : ℕ) (f : ℤ → ℕ) :
    ∑ i ∈ Finset.Ico a (a + S), f i = ∑ j ∈ range S, f (a + j) := by
  induction S with
  | zero => simp
  | succ n ih =>
    have hI : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Ico]
      push_cast
      constructor <;> intro h <;> omega
    rw [hI, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]
end Formalism.MainNotions.N.FrobeniusPowerSeries
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) (a : ℤ) (S N : ℕ)
    (ha : ∀ i ∈ Finset.Ico a (a + S), i ≠ 0 ∧ |i| ≤ (N : ℤ)) :
    ∃ m : ℕ, m + S ≤ N ∧ ∑ i ∈ Finset.Ico a (a + S), padicValInt l i =
      ∑ j ∈ range S, padicValNat l (m + 1 + j) := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · exact ⟨0, by simp, by simp⟩
  have hfirst := ha a (by simp only [Finset.mem_Ico]; omega)
  have hlast := ha (a + S - 1) (by simp only [Finset.mem_Ico]; omega)
  rw [sum_Ico_int_eq_sum_range_add]
  rcases lt_or_gt_of_ne hfirst.1 with hneg | hpos
  · have hend : a + S ≤ 0 := by
      by_contra hc
      have h0 := ha 0 (by simp only [Finset.mem_Ico]; omega)
      exact h0.1 rfl
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -a - S by omega)
    refine ⟨m, ?_, ?_⟩
    · have := (abs_le.mp hfirst.2).1
      omega
    · rw [← Finset.sum_range_reflect (fun j => padicValNat l (m + 1 + j)) S]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have he : a + (j : ℤ) = -(((m + 1 + (S - 1 - j) : ℕ)) : ℤ) := by omega
      rw [padicValInt, he, Int.natAbs_neg]
      rfl
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ a - 1 by omega)
    refine ⟨m, ?_, ?_⟩
    · have := (abs_le.mp hlast.2).2
      omega
    · apply Finset.sum_congr rfl
      intro j _
      have he : a + (j : ℤ) = ((m + 1 + j : ℕ) : ℤ) := by push_cast; omega
      rw [padicValInt, he]
      rfl
end Formalism.MainNotions.N.FrobeniusPowerSeries
