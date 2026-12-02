-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.exists_x_hit_of_nonneg_of_le_total
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:33:26.830241+00:00
-- url     : https://prove2.me/submissions/0e3123bd-0b74-49c3-96e5-6f24f7ddf6fc

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_25.hex_8b.Thm_SquareMaximality_ClosedWalk_position_succ
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (ω : Word n) (k : ℤ)
    (hk : 0 ≤ k) (hle : k ≤ (total ω).1) :
    ∃ t ≤ n, (position ω t).1 = k := by
  have hnmem : n ∈ xUpperTimes ω k := by
    simp [xUpperTimes, hle]
  have hne : (xUpperTimes ω k).Nonempty := ⟨n, hnmem⟩
  let σ := (xUpperTimes ω k).min' hne
  have hσmem : σ ∈ xUpperTimes ω k := Finset.min'_mem _ _
  have hσle : σ ≤ n := by
    have h := (show σ ≤ n ∧ k ≤ (position ω σ).1 by
      simpa [xUpperTimes] using hσmem)
    exact h.1
  have hkσ : k ≤ (position ω σ).1 := by
    have h := (show σ ≤ n ∧ k ≤ (position ω σ).1 by
      simpa [xUpperTimes] using hσmem)
    exact h.2
  by_cases hσzero : σ = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [hσzero, position_zero] at hkσ
    rw [position_zero]
    omega
  · obtain ⟨t, htσ⟩ := Nat.exists_eq_succ_of_ne_zero hσzero
    have htlt : t < n := by omega
    have htNot : ¬ k ≤ (position ω t).1 := by
      intro ht
      have htmem : t ∈ xUpperTimes ω k := by
        simp [xUpperTimes, ht, show t ≤ n by omega]
      have hmin := Finset.min'_le _ t htmem
      omega
    have hstep := congrArg Prod.fst (position_succ ω htlt)
    have hinc : (ω ⟨t, htlt⟩).vector.1 ≤ 1 := by
      cases ω ⟨t, htlt⟩ <;> norm_num
    refine ⟨t + 1, by omega, ?_⟩
    simp only [Prod.fst_add] at hstep
    rw [htσ] at hkσ
    have hkfinal : k ≤ (position ω (t + 1)).1 := by
      simpa only [Nat.succ_eq_add_one] using hkσ
    omega
end SquareMaximality.ClosedWalk
