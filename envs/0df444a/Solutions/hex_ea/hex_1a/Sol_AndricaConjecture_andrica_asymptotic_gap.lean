-- Prove2me | solution 1 for AndricaConjecture.andrica_asymptotic_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T17:51:44.324928+00:00
-- url     : https://prove2.me/submissions/d3cc82a8-b472-407e-995e-ed17d0cce65c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_86.hex_a1.Thm_AndricaConjecture_andrica_record_gap
import Theorems.hex_0f.hex_eb.Thm_AndricaConjecture_andrica_up_to_maximal_gap_80
import Theorems.hex_da.hex_aa.Thm_AndricaConjecture_andrica_iff_gap_form

open AndricaConjecture

/-- Every prime gap is dominated by the most recent first-occurrence maximal gap.
If that record gap starts above `B`, the record-gap theorem applies; if it starts
at or below `B`, the finite verification through the 80th maximal gap applies. -/
theorem solution (n : Nat)
    (_hn : 18361375334787046697 < Nat.nth Nat.Prime n) :
    (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : Real) <
      2 * Real.sqrt (Nat.nth Nat.Prime n : Real) + 1 := by
  let g : ℕ → ℕ := fun m => Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m
  let S : Finset ℕ := Finset.range (n + 1)
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  let M : ℕ := (S.image g).max' (hS.image g)
  have hM_mem : M ∈ S.image g := Finset.max'_mem _ _
  have hM_max : ∀ m ∈ S, g m ≤ M := by
    intro m hm
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
  obtain ⟨r, hrS, hrM⟩ := Finset.mem_image.mp hM_mem
  let T : Finset ℕ := S.filter (fun m => g m = M)
  have hT : T.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hrS, hrM⟩⟩
  let r0 : ℕ := T.min' hT
  have hr0T : r0 ∈ T := Finset.min'_mem _ _
  have hr0S : r0 ∈ S := (Finset.mem_filter.mp hr0T).1
  have hr0M : g r0 = M := (Finset.mem_filter.mp hr0T).2
  have hr0_min : ∀ m ∈ T, r0 ≤ m := fun m hm => Finset.min'_le _ _ hm
  have hr0_le_n : r0 ≤ n := by
    have := Finset.mem_range.mp hr0S
    omega
  have hrec : ∀ m : ℕ, m < r0 → g m < g r0 := by
    intro m hm
    have hmS : m ∈ S := by
      rw [Finset.mem_range]
      omega
    have hle : g m ≤ M := hM_max m hmS
    have hne : g m ≠ M := by
      intro hEq
      have hmT : m ∈ T := Finset.mem_filter.mpr ⟨hmS, hEq⟩
      have := hr0_min m hmT
      omega
    omega
  have hgn_le : g n ≤ g r0 := by
    have hnS : n ∈ S := by simp [S]
    calc g n ≤ M := hM_max n hnS
      _ = g r0 := hr0M.symm
  have hnth : Nat.nth Nat.Prime r0 ≤ Nat.nth Nat.Prime n :=
    (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hnthR : (Nat.nth Nat.Prime r0 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast hnth
  have hsqrt : Real.sqrt (Nat.nth Nat.Prime r0 : ℝ) ≤
      Real.sqrt (Nat.nth Nat.Prime n : ℝ) :=
    Real.sqrt_le_sqrt hnthR
  have hcast : (g n : ℝ) ≤ (g r0 : ℝ) := by
    exact_mod_cast hgn_le
  have hg_r0 : (g r0 : ℝ) =
      (Nat.nth Nat.Prime (r0 + 1) : ℝ) - (Nat.nth Nat.Prime r0 : ℝ) := by
    have hle : Nat.nth Nat.Prime r0 ≤ Nat.nth Nat.Prime (r0 + 1) :=
      le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self r0))
    simpa [g] using Nat.cast_sub hle
  have hg_n : (g n : ℝ) =
      (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) := by
    have hle : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
      le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
    simpa [g] using Nat.cast_sub hle
  by_cases hB : 18361375334787046697 < Nat.nth Nat.Prime r0
  · have h := andrica_record_gap r0 hB hrec
    have h' : (g r0 : ℝ) < 2 * Real.sqrt (Nat.nth Nat.Prime r0 : ℝ) + 1 := by
      rwa [hg_r0]
    have : (g n : ℝ) < 2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) + 1 := by
      calc (g n : ℝ) ≤ (g r0 : ℝ) := hcast
        _ < 2 * Real.sqrt (Nat.nth Nat.Prime r0 : ℝ) + 1 := h'
        _ ≤ 2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) + 1 := by linarith
    rwa [hg_n] at this
  · have hle : Nat.nth Nat.Prime r0 ≤ 18361375334787046697 := le_of_not_gt hB
    have hfin := andrica_up_to_maximal_gap_80 r0 hle
    have hgap : (g r0 : ℝ) < 2 * Real.sqrt (Nat.nth Nat.Prime r0 : ℝ) + 1 := by
      rw [hg_r0]
      exact (andrica_iff_gap_form r0).mp hfin
    have : (g n : ℝ) < 2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) + 1 := by
      calc (g n : ℝ) ≤ (g r0 : ℝ) := hcast
        _ < 2 * Real.sqrt (Nat.nth Nat.Prime r0 : ℝ) + 1 := hgap
        _ ≤ 2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) + 1 := by linarith
    rwa [hg_n] at this
