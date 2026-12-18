-- Prove2me | solution 1 for AlgoMonoculture.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T05:13:25.536485+00:00
-- url     : https://prove2.me/submissions/cfc7a5e5-4c56-4b83-ad4b-7d266b9e47cb

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
import Definitions.hex_c5.hex_fc.Def_AlgoMonoculture_AlgorithmicPlayer

open AlgoMonoculture TwoPlayerGame

private theorem coord_formula {A : Type*} [Fintype A] [DecidableEq A]
    (i : Player) (σ τ : A → ℝ) :
    (coordinationGame A).expectedPayoff i σ τ = ∑ a, σ a * τ a := by
  simp [expectedPayoff, coordinationGame, mul_ite, Finset.sum_ite_eq]

private theorem div_formula {A : Type*} [Fintype A] [DecidableEq A]
    (i : Player) (σ τ : A → ℝ) :
    (divergenceGame A).expectedPayoff i σ τ =
      (∑ a, σ a) * (∑ b, τ b) - ∑ a, σ a * τ a := by
  have h : ∀ a b : A, (if a = b then (0 : ℝ) else 1) = 1 - if a = b then 1 else 0 := by
    intro a b; split_ifs <;> norm_num
  simp only [expectedPayoff, divergenceGame, h, mul_sub, mul_one, Finset.sum_sub_distrib,
    Finset.sum_mul_sum, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem overlap_nonneg_le_one {A : Type*} [Fintype A] [DecidableEq A]
    (σ τ : A → ℝ) (hσ : σ ∈ stdSimplex ℝ A) (hτ : τ ∈ stdSimplex ℝ A) :
    0 ≤ ∑ a, σ a * τ a ∧ ∑ a, σ a * τ a ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hσ.1 a) (hτ.1 a))
  · calc
      ∑ a, σ a * τ a ≤ ∑ a, σ a := by
        apply Finset.sum_le_sum
        intro a _
        have hle : τ a ≤ 1 := by
          calc
            τ a ≤ ∑ b, τ b := Finset.single_le_sum (fun b _ => hτ.1 b) (Finset.mem_univ a)
            _ = 1 := hτ.2
        nlinarith [hσ.1 a]
      _ = 1 := hσ.2

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (hn : 1 < Fintype.card A)
    {M : Type*} (f : M → A) (m : M) (i : Player) :
    ((divergenceGame A).expectedPayoff i ((AlgorithmicPlayer.ofDeterministic f).dist m)
        ((AlgorithmicPlayer.ofDeterministic f).dist m) = 0 ∧
      ∀ τ₁ ∈ stdSimplex ℝ A, ∀ τ₂ ∈ stdSimplex ℝ A,
        (divergenceGame A).expectedPayoff i ((AlgorithmicPlayer.ofDeterministic f).dist m)
            ((AlgorithmicPlayer.ofDeterministic f).dist m) ≤
          (divergenceGame A).expectedPayoff i τ₁ τ₂) ∧
    ((coordinationGame A).expectedPayoff i ((AlgorithmicPlayer.ofDeterministic f).dist m)
        ((AlgorithmicPlayer.ofDeterministic f).dist m) = 1 ∧
      ∀ τ₁ ∈ stdSimplex ℝ A, ∀ τ₂ ∈ stdSimplex ℝ A,
        (coordinationGame A).expectedPayoff i τ₁ τ₂ ≤
          (coordinationGame A).expectedPayoff i ((AlgorithmicPlayer.ofDeterministic f).dist m)
            ((AlgorithmicPlayer.ofDeterministic f).dist m)) := by
  let δ : A → ℝ := (AlgorithmicPlayer.ofDeterministic f).dist m
  have hδ : δ ∈ stdSimplex ℝ A := (AlgorithmicPlayer.ofDeterministic f).dist_mem m
  have hsum : ∑ a, δ a * δ a = 1 := by
    simp [δ, AlgorithmicPlayer.ofDeterministic]
  have hdiv : (divergenceGame A).expectedPayoff i δ δ = 0 := by
    rw [div_formula, hδ.2, hsum]
    norm_num
  have hcoord : (coordinationGame A).expectedPayoff i δ δ = 1 := by
    rw [coord_formula, hsum]
  refine ⟨⟨hdiv, ?_⟩, ⟨hcoord, ?_⟩⟩
  · intro τ₁ h₁ τ₂ h₂
    rw [show (AlgorithmicPlayer.ofDeterministic f).dist m = δ from rfl, hdiv,
      div_formula, h₁.2, h₂.2]
    have := (overlap_nonneg_le_one τ₁ τ₂ h₁ h₂).2
    linarith
  · intro τ₁ h₁ τ₂ h₂
    rw [show (AlgorithmicPlayer.ofDeterministic f).dist m = δ from rfl, hcoord,
      coord_formula]
    exact (overlap_nonneg_le_one τ₁ τ₂ h₁ h₂).2

