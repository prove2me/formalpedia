-- Prove2me | solution 1 for KhachiyanRound.BCD.line_identity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:11:05.111569+00:00
-- url     : https://prove2.me/submissions/a2961168-5b58-4f97-b434-010ed6daca76

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_cd.hex_c4.Def_KhachiyanRound_BCD_Setting

open scoped Pointwise
open Matrix KhachiyanRound.BCD

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : ι → Fin n → ℝ) (p : ι → ℝ) (hp : p ∈ SF a) (j : ι) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    F a ((1 - τ) • p + τ • Pi.single j 1) =
      F a p + ((n : ℝ) - 1) * Real.log (1 - τ) + Real.log (1 + τ * (w a p j - 1)) := by
  obtain ⟨⟨hp0, -⟩, hdet⟩ := hp
  set M := momentMatrix a p with hM
  have h1τ : 0 < 1 - τ := by linarith
  -- the new moment matrix
  have hnew : momentMatrix a ((1 - τ) • p + τ • Pi.single j 1) =
      (1 - τ) • M + τ • vecMulVec (a j) (a j) := by
    simp only [hM, momentMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
      Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  -- w ≥ 0
  have hPSD : M.PosSemidef := by
    rw [hM, momentMatrix]
    refine posSemidef_sum _ fun i _ => ?_
    have := posSemidef_vecMulVec_self_star (a i)
    simpa using this.smul (hp0 i)
  have hw : 0 ≤ w a p j := by
    have := hPSD.inv.dotProduct_mulVec_nonneg (a j)
    simpa [w, hM] using this
  -- determinant
  have hB : IsUnit ((1 - τ) • M).det := by
    rw [det_smul]; exact (mul_pos (pow_pos h1τ _) hdet).ne'.isUnit
  have hdetnew : ((1 - τ) • M + τ • vecMulVec (a j) (a j)).det =
      (1 - τ) ^ n * M.det * (1 + τ / (1 - τ) * w a p j) := by
    have e : τ • vecMulVec (a j) (a j) =
        replicateCol Unit (τ • a j) * replicateRow Unit (a j) := by
      rw [← vecMulVec_eq]; ext; simp [vecMulVec_apply, mul_assoc]
    rw [e, det_add_replicateCol_mul_replicateRow hB, det_smul, Fintype.card_fin]
    congr 1
    have : Invertible (1 - τ) := invertibleOfNonzero h1τ.ne'
    rw [det_unique, Matrix.inv_smul M _ hdet.ne'.isUnit, invOf_eq_inv]
    simp [Matrix.mul_apply, w, dotProduct, mulVec, ← hM, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hq : 0 < 1 + τ * (w a p j - 1) := by nlinarith
  have hrw : (1 - τ) ^ n * M.det * (1 + τ / (1 - τ) * w a p j) =
      M.det * (1 - τ) ^ n * (1 + τ * (w a p j - 1)) / (1 - τ) := by
    field_simp; ring
  rw [F, hnew, hdetnew, hrw, Real.log_div (by positivity) h1τ.ne',
    Real.log_mul (by positivity) hq.ne', Real.log_mul hdet.ne' (by positivity), Real.log_pow, F]
  ring
