-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.pow_l_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:11:24.080209+00:00
-- url     : https://prove2.me/submissions/2cd025ac-0b0d-4d2c-bffd-fe2340278381

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
import Theorems.hex_33.hex_f8.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_zero_lt_one__0d6f370731b5
import Theorems.hex_89.hex_da.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_one_lt_two__202686358cc4
import Theorems.hex_52.hex_ff.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_natCast_nonneg
import Theorems.hex_06.hex_a1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_val_eq_zero_of_sub_one
import Theorems.hex_f6.hex_fb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_le_val_one_add_pow_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
theorem _root_.solution (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (hvl : v (l : LL) = 1) {y : LL}
    {a : WithTop ℚ} (ha : 1 ≤ a) (h : v (y - 1) = a) : v (y ^ l - 1) = a + 1 := by
  obtain ⟨π, hπdef⟩ : ∃ π, π = y - 1 := ⟨_, rfl⟩
  have hy : y = 1 + π := by rw [hπdef]; ring
  subst hy
  have hπ : v π = a := by rw [← h, add_sub_cancel_left]
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one' ha
  have hy0 : v (1 + π) = 0 := val_eq_zero_of_sub_one v (by rw [h]; exact ha0)
  obtain ⟨t, ht⟩ : ∃ t, l = 2 * t + 1 := by
    rcases hl.eq_two_or_odd' with h2 | hodd
    · exact absurd h2 hl2
    · obtain ⟨t, ht⟩ := hodd; exact ⟨t, ht⟩
  have hsumN : (∑ i ∈ Finset.range l, i) = l * t := by
    have h2 := Finset.sum_range_id_mul_two l
    have hl1 : l - 1 = 2 * t := by omega
    rw [hl1] at h2
    have h3 : (∑ i ∈ Finset.range l, i) * 2 = (l * t) * 2 := by rw [h2]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) h3
  have hsum : (∑ k ∈ Finset.range l, (k : LL)) = (l : LL) * t := by
    have := congrArg (Nat.cast : ℕ → LL) hsumN
    push_cast at this
    exact this
  have hk : ∀ k : ℕ, (1 + π) ^ k = 1 + π * (k : LL) + ((1 + π) ^ k - 1 - (k : LL) * π) :=
    fun k => by ring
  have eS : (∑ k ∈ Finset.range l, (1 + π) ^ k) = (l : LL) + (π * ((l : LL) * t)
      + ∑ k ∈ Finset.range l, ((1 + π) ^ k - 1 - (k : LL) * π)) := by
    rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum, add_assoc]
  have h11 : (1 : WithTop ℚ) + 1 ≤ a + 1 := add_le_add ha (le_refl 1)
  have hB : v (l : LL) < v (π * ((l : LL) * t)
      + ∑ k ∈ Finset.range l, ((1 + π) ^ k - 1 - (k : LL) * π)) := by
    rw [hvl]
    apply AddValuation.map_lt_add
    · rw [AddValuation.map_mul, AddValuation.map_mul, hvl, hπ]
      refine lt_of_lt_of_le one_lt_two' (le_trans h11 ?_)
      exact add_le_add (le_refl a) (le_add_of_nonneg_right (natCast_nonneg v t))
    · refine lt_of_lt_of_le one_lt_two' (le_trans (add_le_add ha ha) ?_)
      exact AddValuation.map_le_sum v (fun k _ => le_val_one_add_pow_sub v π (le_of_eq hy0.symm) hπ k)
  have hS : v (∑ k ∈ Finset.range l, (1 + π) ^ k) = 1 := by
    rw [eS, AddValuation.map_add_eq_of_lt_left v hB, hvl]
  have e1 : (1 + π) ^ l - 1 = π * (∑ k ∈ Finset.range l, (1 + π) ^ k) := by
    have := geom_sum_mul (1 + π) l
    rw [add_sub_cancel_left] at this
    rw [← this, mul_comm]
  rw [e1, AddValuation.map_mul, hπ, hS]
end Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
