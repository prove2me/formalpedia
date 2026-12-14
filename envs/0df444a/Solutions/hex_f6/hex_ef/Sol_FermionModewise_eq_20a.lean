-- Prove2me | solution 1 for FermionModewise.eq_20a
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:06.05877+00:00
-- url     : https://prove2.me/submissions/770d4bdf-b8f9-45e1-8e85-8cbe3a15b348

import Mathlib
import Definitions.hex_b6.hex_c7.Def_FermionModewise_williamson

open Matrix FermionModewise
open scoped Kronecker

private lemma williamson_mul_const {μ : Type} [Fintype μ] [DecidableEq μ] (lam : ℝ) :
    (williamson fun _ : μ => lam) * (williamson fun _ : μ => lam) =
      (-(lam ^ 2)) • (1 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) := by
  have hw : (williamson fun _ : μ => lam) = (1 : Matrix μ μ ℝ) ⊗ₖ (lam • J2) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j <;> simp [williamson, one_apply, hij]
  have hj : (lam • J2) * (lam • J2) = (-(lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J2, Matrix.mul_apply, Fin.sum_univ_two, one_apply, pow_two]
  rw [hw, ← mul_kronecker_mul, Matrix.one_mul, hj, kronecker_smul, one_kronecker_one]

theorem solution {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (lam lam0 : ℝ) (hlam : 0 ≤ lam) (hlam0 : 0 ≤ lam0) (K : Matrix (α × Fin 2) (β × Fin 2) ℝ)
    (h : Matrix.fromBlocks (williamson fun _ : α => lam) K (-Kᵀ) (williamson fun _ : β => lam) *
        Matrix.fromBlocks (williamson fun _ : α => lam) K (-Kᵀ) (williamson fun _ : β => lam) =
      (-(lam0 ^ 2)) • (1 : Matrix ((α × Fin 2) ⊕ (β × Fin 2)) ((α × Fin 2) ⊕ (β × Fin 2)) ℝ)) :
    K * Kᵀ = (lam0 ^ 2 - lam ^ 2) • (1 : Matrix (α × Fin 2) (α × Fin 2) ℝ) ∧
      Kᵀ * K = (lam0 ^ 2 - lam ^ 2) • (1 : Matrix (β × Fin 2) (β × Fin 2) ℝ) ∧
      (lam ≠ lam0 → Fintype.card α = Fintype.card β) := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at h
  obtain ⟨ha, _, _, hb⟩ := h
  rw [williamson_mul_const, Matrix.mul_neg, neg_smul, neg_smul, ← neg_add, neg_inj] at ha
  rw [williamson_mul_const, Matrix.neg_mul, neg_smul, neg_smul, ← neg_add, neg_inj] at hb
  have hA := eq_sub_of_add_eq' ha
  have hB := eq_sub_of_add_eq hb
  rw [← sub_smul] at hA hB
  refine ⟨hA, hB, fun hne => ?_⟩
  have hd : lam0 ^ 2 - lam ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (mt (sq_eq_sq₀ hlam0 hlam).mp hne.symm)
  have ht := trace_mul_comm K Kᵀ
  rw [hA, hB, trace_smul, trace_smul, trace_one, trace_one, smul_eq_mul, smul_eq_mul] at ht
  have hc : Fintype.card (α × Fin 2) = Fintype.card (β × Fin 2) := by
    exact_mod_cast mul_left_cancel₀ hd ht
  simpa [Fintype.card_prod] using hc
