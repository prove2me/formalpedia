-- Prove2me | solution 2 for IQCAlg.Main.telescoped
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:12.367155+00:00
-- url     : https://prove2.me/submissions/d4680388-722d-49fa-aea2-c8c2c238ca95

import Definitions.hex_94.hex_43.Def_IQCAlg_Main_Setting
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Matrix IQCAlg.Main

private theorem prob_qf_add {ι : Type*} [Fintype ι]
    (P Q : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (P + Q) v = qf P v + qf Q v := by
  simp only [qf, Matrix.add_mulVec, dotProduct_add]

private theorem prob_qf_sub {ι : Type*} [Fintype ι]
    (P Q : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (P - Q) v = qf P v - qf Q v := by
  simp only [qf, Matrix.sub_mulVec, dotProduct_sub]

private theorem prob_qf_smul {ι : Type*} [Fintype ι]
    (a : ℝ) (P : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (a • P) v = a * qf P v := by
  simp only [qf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem prob_qf_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (H : Matrix ι κ ℝ) (v : κ → ℝ) :
    qf (Hᵀ * P * H) v = qf P (H *ᵥ v) := by
  simp only [qf, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem prob_qf_initial {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (v : ι → ℝ) (w : κ → ℝ) :
    qf (Matrix.fromBlocks P 0 0 (0 : Matrix κ κ ℝ)) (Sum.elim v w) = qf P v := by
  simp [qf, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Function.comp_def]

private theorem prob_one_step {nξ d nζ nz : ℕ}
    (A : Matrix (Fin nξ) (Fin nξ) ℝ) (B : Matrix (Fin nξ) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin nξ) ℝ) (Ψ : IQCFilter d nζ nz)
    (M : Matrix (Fin nz) (Fin nz) ℝ)
    (P : Matrix (Fin nξ ⊕ Fin nζ) (Fin nξ ⊕ Fin nζ) ℝ) (lam ρ : ℝ)
    (hLMI : (-(lmiMat A B C Ψ M P lam ρ)).PosSemidef)
    (xs : Fin nξ ⊕ Fin nζ → ℝ) (us : Fin d → ℝ) (zs : Fin nz → ℝ)
    (hxs : xs = Ahat A C Ψ *ᵥ xs + Bhat B Ψ *ᵥ us)
    (hzs : zs = Chat C Ψ *ᵥ xs + Dhat Ψ *ᵥ us)
    (x : Fin nξ ⊕ Fin nζ → ℝ) (u : Fin d → ℝ) :
    qf P (Ahat A C Ψ *ᵥ x + Bhat B Ψ *ᵥ u - xs) - ρ ^ 2 * qf P (x - xs) +
        lam * qf M (Chat C Ψ *ᵥ x + Dhat Ψ *ᵥ u - zs) ≤ 0 := by
  have hxlin : Ahat A C Ψ *ᵥ x + Bhat B Ψ *ᵥ u - xs =
      Ahat A C Ψ *ᵥ (x - xs) + Bhat B Ψ *ᵥ (u - us) := by
    calc
      _ = Ahat A C Ψ *ᵥ x + Bhat B Ψ *ᵥ u -
          (Ahat A C Ψ *ᵥ xs + Bhat B Ψ *ᵥ us) := by rw [← hxs]
      _ = _ := by simp only [Matrix.mulVec_sub]; abel
  have hzlin : Chat C Ψ *ᵥ x + Dhat Ψ *ᵥ u - zs =
      Chat C Ψ *ᵥ (x - xs) + Dhat Ψ *ᵥ (u - us) := by
    calc
      _ = Chat C Ψ *ᵥ x + Dhat Ψ *ᵥ u -
          (Chat C Ψ *ᵥ xs + Dhat Ψ *ᵥ us) := by rw [← hzs]
      _ = _ := by simp only [Matrix.mulVec_sub]; abel
  have hl : lmiMat A B C Ψ M P lam ρ =
      (Matrix.fromCols (Ahat A C Ψ) (Bhat B Ψ))ᵀ * P *
        Matrix.fromCols (Ahat A C Ψ) (Bhat B Ψ) -
      ρ ^ 2 • Matrix.fromBlocks P 0 0 (0 : Matrix (Fin d) (Fin d) ℝ) +
      lam • ((Matrix.fromCols (Chat C Ψ) (Dhat Ψ))ᵀ * M *
        Matrix.fromCols (Chat C Ψ) (Dhat Ψ)) := by
    simp only [lmiMat, Matrix.transpose_fromCols, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
    ext i j
    cases i <;> cases j <;> simp
  have hm : qf (lmiMat A B C Ψ M P lam ρ) (Sum.elim (x - xs) (u - us)) ≤ 0 := by
    simpa only [qf, star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
      using hLMI.dotProduct_mulVec_nonneg (Sum.elim (x - xs) (u - us))
  rw [hl, prob_qf_add, prob_qf_sub, prob_qf_smul, prob_qf_smul,
    prob_qf_congruence, prob_qf_congruence, prob_qf_initial] at hm
  rw [hxlin, hzlin]
  simpa only [Matrix.fromCols_mulVec_sumElim] using hm

theorem solution {nξ d nζ nz : ℕ}
    (A : Matrix (Fin nξ) (Fin nξ) ℝ) (B : Matrix (Fin nξ) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin nξ) ℝ) (Ψ : IQCFilter d nζ nz)
    (M : Matrix (Fin nz) (Fin nz) ℝ)
    (P : Matrix (Fin nξ ⊕ Fin nζ) (Fin nξ ⊕ Fin nζ) ℝ) (lam ρ : ℝ) (hρ : 0 < ρ)
    (hLMI : (-(lmiMat A B C Ψ M P lam ρ)).PosSemidef)
    (xs : Fin nξ ⊕ Fin nζ → ℝ) (us : Fin d → ℝ) (zs : Fin nz → ℝ)
    (hxs : xs = Ahat A C Ψ *ᵥ xs + Bhat B Ψ *ᵥ us)
    (hzs : zs = Chat C Ψ *ᵥ xs + Dhat Ψ *ᵥ us)
    (x : ℕ → Fin nξ ⊕ Fin nζ → ℝ) (u : ℕ → Fin d → ℝ) (z : ℕ → Fin nz → ℝ)
    (hx : ∀ k, x (k + 1) = Ahat A C Ψ *ᵥ x k + Bhat B Ψ *ᵥ u k)
    (hz : ∀ k, z k = Chat C Ψ *ᵥ x k + Dhat Ψ *ᵥ u k) :
    ∀ k : ℕ,
      ρ ^ (-2 * (k : ℤ) + 2) * qf P (x k - xs) - ρ ^ 2 * qf P (x 0 - xs) +
          lam * ∑ t ∈ Finset.range k, (ρ ^ (2 * t))⁻¹ * qf M (z t - zs) ≤ 0 := by
  have hstep (k : ℕ) :
      qf P (x (k + 1) - xs) - ρ ^ 2 * qf P (x k - xs) +
        lam * qf M (z k - zs) ≤ 0 := by
    rw [hx k, hz k]
    exact prob_one_step A B C Ψ M P lam ρ hLMI xs us zs hxs hzs (x k) (u k)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : 0 ≤ (ρ ^ (2 * k))⁻¹ := le_of_lt (inv_pos.mpr (pow_pos hρ _))
    have hweighted := mul_nonpos_of_nonneg_of_nonpos hw (hstep k)
    have he : -2 * ((k + 1 : ℕ) : ℤ) + 2 = -((2 * k : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;> ring
    have hnext : ρ ^ (-2 * ((k + 1 : ℕ) : ℤ) + 2) = (ρ ^ (2 * k))⁻¹ := by
      simp only [he, _root_.zpow_neg, _root_.zpow_natCast]
    have hprev : ρ ^ (-2 * (k : ℤ) + 2) = (ρ ^ (2 * k))⁻¹ * ρ ^ 2 := by
      calc
        ρ ^ (-2 * (k : ℤ) + 2) = ρ ^ (-((2 * k : ℕ) : ℤ)) * ρ ^ (2 : ℤ) := by
          rw [← zpow_add₀ (ne_of_gt hρ)]
          congr 1 <;> simp only [Nat.cast_mul, Nat.cast_ofNat] <;> ring
        _ = (ρ ^ (2 * k))⁻¹ * ρ ^ 2 := by
          simp only [_root_.zpow_neg, _root_.zpow_natCast, _root_.zpow_ofNat]
    rw [hprev] at ih
    rw [hnext, Finset.sum_range_succ]
    nlinarith only [ih, hweighted]
