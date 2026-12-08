-- Prove2me | solution 1 for FiniteEnergyPlane.finiteDimensional_ker_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:10:52.292537+00:00
-- url     : https://prove2.me/submissions/65aae9c2-e4ba-46ac-ad50-628c32680224

import Mathlib.Analysis.Normed.Module.FiniteDimension

open Metric Filter Topology

/-- A continuous linear map `T : X → Y` has a finite-dimensional kernel when `X` lies in the
closure of a set `A ⊆ X` such that every sequence in `A` of norm at most `2` whose images tend to
`0` has a subsequence converging to a point of `A` in the kernel. -/
theorem solution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Submodule ℝ E) (Y : Submodule ℝ F)
    (T : X →L[ℝ] Y) (A : Set E) (hA : A ⊆ X) (hXA : (X : Set E) ⊆ closure A)
    (hcomp : ∀ a : ℕ → E, ∀ ha : ∀ n, a n ∈ A, (∀ n, ‖a n‖ ≤ 2) →
      Tendsto (fun n => ‖(T ⟨a n, hA (ha n)⟩ : F)‖) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : E, ∃ hb : b ∈ A, (T ⟨b, hA hb⟩ : F) = 0 ∧
        Tendsto (fun n => ‖a (φ n) - b‖) atTop (𝓝 0)) :
    FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] Y)) := by
  apply FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one
  rw [isCompact_iff_isSeqCompact]
  intro k hk
  set e : ℕ → E := fun n => ((k n : X) : E) with he_def
  have hkT : ∀ n, T (k n : X) = 0 := fun n => (k n).2
  have hkn : ∀ n, ‖e n‖ ≤ 1 := fun n => by
    have := hk n
    rw [mem_closedBall_zero_iff] at this
    exact this
  choose a ha hd using fun n => Metric.mem_closure_iff.mp (hXA (k n : X).2) (1 / ((n:ℝ) + 1))
    (by positivity)
  have hd' : ∀ n, ‖a n - e n‖ < 1 / ((n:ℝ) + 1) := fun n => by
    rw [norm_sub_rev, ← dist_eq_norm]; exact hd n
  have hle1 : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have ha2 : ∀ n, ‖a n‖ ≤ 2 := fun n => by
    have h1 := norm_sub_norm_le (a n) (e n)
    linarith [hd' n, hkn n, hle1 n]
  have hTa : ∀ n, ‖(T ⟨a n, hA (ha n)⟩ : F)‖ ≤ ‖T‖ * (1 / ((n:ℝ) + 1)) := fun n => by
    have : T ⟨a n, hA (ha n)⟩ = T (⟨a n, hA (ha n)⟩ - (k n : X)) := by
      rw [map_sub, hkT, sub_zero]
    show ‖T ⟨a n, hA (ha n)⟩‖ ≤ _
    rw [this]
    refine (T.le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (hd' n).le
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hTa0 : Tendsto (fun n => ‖(T ⟨a n, hA (ha n)⟩ : F)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) hTa ?_
    simpa using hlim0.const_mul ‖T‖
  obtain ⟨φ, hφ, b, hbA, hTb, hconv⟩ := hcomp a ha ha2 hTa0
  have hbX : b ∈ X := hA hbA
  have hbK : (⟨b, hbX⟩ : X) ∈ LinearMap.ker (T : X →ₗ[ℝ] Y) := by
    rw [LinearMap.mem_ker]
    exact Subtype.ext hTb
  have hφ0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := hlim0.comp hφ.tendsto_atTop
  have hconv2 : Tendsto (fun n => ‖e (φ n) - b‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => 1 / ((φ n : ℝ) + 1) + ‖a (φ n) - b‖) atTop (𝓝 0) := by
      simpa using hφ0.add hconv
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum
    have h1 : e (φ n) - b = (e (φ n) - a (φ n)) + (a (φ n) - b) := by abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev]
    exact add_le_add (hd' (φ n)).le le_rfl
  refine ⟨⟨⟨b, hbX⟩, hbK⟩, ?_, φ, hφ, ?_⟩
  · rw [mem_closedBall_zero_iff]
    show ‖b‖ ≤ 1
    have ht : Tendsto (fun n => e (φ n)) atTop (𝓝 b) := tendsto_iff_norm_sub_tendsto_zero.mpr hconv2
    exact le_of_tendsto ht.norm (Filter.Eventually.of_forall fun n => hkn (φ n))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hconv2


