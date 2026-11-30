-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.network_nash_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:45:08.614007+00:00
-- url     : https://prove2.me/submissions/f19a201c-d859-4510-8776-a3e46f350a73

import Mathlib
import Definitions.hex_52.hex_d8.Def_NetworkEquilibriumCLS_LinearNash_Games

open Finset NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.NIAux

theorem update_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)]
    (σ : ∀ i, S i → ℝ) (i : ι) (τ : S i → ℝ) (s : ∀ j, S j) :
    AGT.profileProb (Function.update σ i τ) s =
      ∑ P : S i, τ P * AGT.profileProb (Function.update σ i (fun S' => if S' = P then 1 else 0)) s := by
  unfold AGT.profileProb
  have key : ∀ (g : S i → ℝ), ∏ j, Function.update σ i g j (s j) = g (s i) * ∏ j ∈ univ.erase i, σ j (s j) := by
    intro g
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [key]
  simp_rw [key]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem update_linear {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)]
    (u : ι → (∀ i, S i) → ℝ) (σ : ∀ i, S i → ℝ) (i : ι) (τ : S i → ℝ) :
    AGT.expectedPayoff u (Function.update σ i τ) i =
      ∑ P : S i, τ P * AGT.expectedPayoff u (Function.update σ i (fun S' => if S' = P then 1 else 0)) i := by
  unfold AGT.expectedPayoff
  simp_rw [update_prod σ i τ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem mixedNash_iff_pure {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)]
    (u : ι → (∀ i, S i) → ℝ) (σ : ∀ i, S i → ℝ) :
    AGT.IsMixedNash u σ ↔ AGT.IsMixedProfile σ ∧ ∀ i (P : S i),
      AGT.expectedPayoff u (Function.update σ i (fun S' => if S' = P then 1 else 0)) i ≤
        AGT.expectedPayoff u σ i := by
  constructor
  · rintro ⟨hσ, h⟩
    refine ⟨hσ, fun i P => h i _ ⟨fun a => by dsimp only; split_ifs <;> norm_num, ?_⟩⟩
    simp
  · rintro ⟨hσ, h⟩
    refine ⟨hσ, fun i τ hτ => ?_⟩
    rw [update_linear]
    calc ∑ P : S i, τ P * AGT.expectedPayoff u (Function.update σ i (fun S' => if S' = P then 1 else 0)) i
        ≤ ∑ P : S i, τ P * AGT.expectedPayoff u σ i :=
          Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (h i P) (hτ.1 P)
      _ = AGT.expectedPayoff u σ i := by rw [← Finset.sum_mul, hτ.2, one_mul]

end NetworkEquilibriumCLS.LinearNash.NIAux

theorem solution :
    ∀ (G : Network), NetworkValid G → ∀ σ : ∀ i, PathAction G i → ℝ,
    NetworkNash G σ ↔ AGT.IsMixedNash (networkPayoff G) σ := by
  intro G _ σ
  rw [NetworkEquilibriumCLS.LinearNash.NIAux.mixedNash_iff_pure]
  rfl
