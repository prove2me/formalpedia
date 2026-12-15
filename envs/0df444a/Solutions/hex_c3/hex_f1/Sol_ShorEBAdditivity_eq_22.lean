-- Prove2me | solution 1 for ShorEBAdditivity.eq_22
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:41:22.164679+00:00
-- url     : https://prove2.me/submissions/9ae65cea-452d-4c26-b704-060959a02598

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_42.hex_06.Def_ShorEBAdditivity_sigmaABC

open QAlgorithms ShorEBAdditivity
open scoped Kronecker Matrix

namespace ShorEq22Aux

lemma chan_expand {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : Superop ι κ) (hΨ : IsChannel Ψ) (X : Matrix ι ι ℂ) :
    Ψ X = ∑ i, ∑ j, X i j • Ψ (Matrix.single i j 1) := by
  obtain ⟨m, E, -, hE⟩ := hΨ
  simp only [hE, krausApply]
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show Matrix.single k i (X k i) = X k i • Matrix.single k i (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]]
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma chan_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : Superop ι κ) (hΨ : IsChannel Ψ) (X : Matrix ι ι ℂ) : (Ψ X).trace = X.trace := by
  obtain ⟨m, E, hK, hE⟩ := hΨ
  rw [hE, krausApply, Matrix.trace_sum]
  have : ∀ j, (E j * X * (E j)ᴴ).trace = ((E j)ᴴ * E j * X).trace := fun j => by
    rw [Matrix.trace_mul_cycle]
  simp_rw [this, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [hK, one_mul]

lemma trace_pure {ι : Type*} [Fintype ι] (a : EuclideanSpace ℂ ι) (ha : ‖a‖ = 1) :
    (pureDensity a).trace = 1 := by
  have h := ha
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Matrix.trace, pureDensity, Matrix.diag, Matrix.of_apply, Complex.mul_conj]
  rw [← Complex.ofReal_one, ← h, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq]

lemma traceLeft_kron {α β : Type*} [Fintype α] (C : Matrix α α ℂ) (D : Matrix β β ℂ) :
    traceLeft (C ⊗ₖ D) = C.trace • D := by
  ext b b'
  simp [traceLeft, Matrix.kronecker, Matrix.trace, Finset.sum_mul]

lemma traceLeft_sum {α β ι : Type*} [Fintype α] (s : Finset ι) (c : ι → ℂ)
    (M : ι → Matrix (α × β) (α × β) ℂ) :
    traceLeft (∑ i ∈ s, c i • M i) = ∑ i ∈ s, c i • traceLeft (M i) := by
  ext b b'
  simp only [traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]; simp [Finset.mul_sum]

end ShorEq22Aux

open ShorEq22Aux in
theorem solution {A A' B B' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (Ψ : Superop A A') (Φ : Superop B B') (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) {m : ℕ} (q : Fin m → ℝ)
    (a : Fin m → EuclideanSpace ℂ A) (ha : ∀ j, ‖a j‖ = 1) (b : Fin m → EuclideanSpace ℂ B')
    (hdec : idTensorSuperop Φ ρ = ∑ j, (q j : ℂ) • (pureDensity (a j) ⊗ₖ pureDensity (b j))) :
    traceLeft (traceRight (sigmaABC Ψ q a b)) = ∑ j, (q j : ℂ) • pureDensity (b j) ∧
      ∑ j, (q j : ℂ) • pureDensity (b j) = traceLeft (idTensorSuperop Φ ρ) ∧
      traceLeft (idTensorSuperop Φ ρ) = Φ (traceLeft ρ) := by
  have h1 : traceRight (sigmaABC Ψ q a b) =
      ∑ j, (q j : ℂ) • (Ψ (pureDensity (a j)) ⊗ₖ pureDensity (b j)) := by
    ext x y
    simp only [traceRight, sigmaABC, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, traceLeft_sum]
    simp only [traceLeft_kron, chan_trace Ψ hΨ, trace_pure _ (ha _), one_smul]
  · rw [hdec, traceLeft_sum]
    simp only [traceLeft_kron, trace_pure _ (ha _), one_smul]
  · ext x y
    simp only [traceLeft, idTensorSuperop, Matrix.of_apply]
    rw [chan_expand Φ hΦ (Matrix.of fun b b' => ∑ a, ρ (a, b) (a, b'))]
    simp_rw [chan_expand Φ hΦ (Matrix.of fun i i' => ρ (_, i) (_, i'))]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
