-- Prove2me | solution 1 for IQCAlg.Main.telescoped
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:00.275075+00:00
-- url     : https://prove2.me/submissions/5c1a7fdd-898e-4586-b6cc-bce9eb16fc68

import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_94.hex_43.Def_IQCAlg_Main_Setting
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Ring

open Matrix IQCAlg.Main

private lemma mixed_qf {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (B : Matrix μ ι ℝ) (P : Matrix μ μ ℝ) (C : Matrix μ κ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) :
    x ⬝ᵥ ((Bᵀ * P * C) *ᵥ y) =
      (B *ᵥ x) ⬝ᵥ (P *ᵥ (C *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma block_qf {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix μ ι ℝ) (D : Matrix μ κ ℝ)
    (P : Matrix ι ι ℝ) (M : Matrix μ μ ℝ) (lam rho : ℝ)
    (x : ι → ℝ) (u : κ → ℝ) :
    (Sum.elim x u) ⬝ᵥ
      ((fromBlocks (Aᵀ * P * A - rho ^ 2 • P) (Aᵀ * P * B)
          (Bᵀ * P * A) (Bᵀ * P * B) +
          lam • ((fromCols C D)ᵀ * M * fromCols C D)) *ᵥ Sum.elim x u) =
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) -
        rho ^ 2 * (x ⬝ᵥ (P *ᵥ x)) +
        lam * ((C *ᵥ x + D *ᵥ u) ⬝ᵥ (M *ᵥ (C *ᵥ x + D *ᵥ u))) := by
  simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul, mixed_qf, fromCols_mulVec_sumElim, fromBlocks_mulVec,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, sumElim_dotProduct_sumElim,
    sub_mulVec, dotProduct_sub, mulVec_add, add_dotProduct]
  ring

private lemma block_dissipation {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix μ ι ℝ) (D : Matrix μ κ ℝ)
    (P : Matrix ι ι ℝ) (M : Matrix μ μ ℝ) (lam rho : ℝ)
    (h : (-(fromBlocks (Aᵀ * P * A - rho ^ 2 • P) (Aᵀ * P * B)
      (Bᵀ * P * A) (Bᵀ * P * B) + lam • ((fromCols C D)ᵀ * M * fromCols C D))).PosSemidef)
    (x : ι → ℝ) (u : κ → ℝ) :
    (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) -
      rho ^ 2 * (x ⬝ᵥ (P *ᵥ x)) +
      lam * ((C *ᵥ x + D *ᵥ u) ⬝ᵥ (M *ᵥ (C *ᵥ x + D *ᵥ u))) ≤ 0 := by
  have hh := h.dotProduct_mulVec_nonneg (Sum.elim x u)
  simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg] at hh
  rw [block_qf] at hh
  exact hh

/-- (3.10), proof of Theorem 4, p. 11. If `(P, λ)` satisfies the LMI (3.9) and
`(x⋆, u⋆, z⋆)` is a fixed point of (3.7) (`x⋆ = Âx⋆ + B̂u⋆`, `z⋆ = Ĉx⋆ + D̂u⋆`), then for every
state `x` and input `u`, with `x⁺ = Âx + B̂u` and `z = Ĉx + D̂u`,
`(x⁺ − x⋆)ᵀP(x⁺ − x⋆) − ρ²(x − x⋆)ᵀP(x − x⋆) + λ(z − z⋆)ᵀM(z − z⋆) ≤ 0`. -/
private theorem iqc_step {nξ d nζ nz : ℕ}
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
  have hstep := block_dissipation
    (Ahat A C Ψ) (Bhat B Ψ) (Chat C Ψ) (Dhat Ψ)
    P M lam ρ
    (by simpa only [lmiMat] using hLMI)
    (x - xs) (u - us)
  have hstate :
      Ahat A C Ψ *ᵥ (x - xs) + Bhat B Ψ *ᵥ (u - us) =
        Ahat A C Ψ *ᵥ x + Bhat B Ψ *ᵥ u - xs := by
    rw [mulVec_sub, mulVec_sub, sub_add_sub_comm, ← hxs]
  have houtput :
      Chat C Ψ *ᵥ (x - xs) + Dhat Ψ *ᵥ (u - us) =
        Chat C Ψ *ᵥ x + Dhat Ψ *ᵥ u - zs := by
    rw [mulVec_sub, mulVec_sub, sub_add_sub_comm, ← hzs]
  simpa only [hstate, houtput, qf] using hstep


open scoped BigOperators

private theorem weighted_telescope (a : ℝ) (ha : 0 < a)
    (V Q : ℕ → ℝ) (lam : ℝ)
    (hstep : ∀ k : ℕ, V (k + 1) - a * V k + lam * Q k ≤ 0) :
    ∀ k : ℕ, a * (a ^ k)⁻¹ * V k - a * V 0 +
      lam * ∑ t ∈ Finset.range k, (a ^ t)⁻¹ * Q t ≤ 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : 0 ≤ (a ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg ha.le k)
    have hs := mul_nonpos_of_nonneg_of_nonpos hw (hstep k)
    have hfac : a * (a ^ (k + 1))⁻¹ = (a ^ k)⁻¹ := by
      rw [pow_succ, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    calc
      _ =
          (a * (a ^ k)⁻¹ * V k - a * V 0 +
            lam * ∑ t ∈ Finset.range k, (a ^ t)⁻¹ * Q t) +
          (a ^ k)⁻¹ * (V (k + 1) - a * V k + lam * Q k) := by
        rw [Finset.sum_range_succ, hfac]
        ring
      _ ≤ 0 := add_nonpos ih hs

private theorem rho_weight (rho : ℝ) (hrho : 0 < rho) (k : ℕ) :
    rho ^ 2 * ((rho ^ 2) ^ k)⁻¹ = rho ^ (-2 * (k : ℤ) + 2) := by
  rw [zpow_add₀ hrho.ne']
  have hneg : rho ^ (-2 * (k : ℤ)) = (rho ^ (2 * k))⁻¹ := by
    rw [neg_mul, _root_.zpow_neg]
    congr 1
  rw [hneg]
  norm_cast
  rw [pow_mul]
  ring


/-- Proof of Theorem 4, telescoped display, p. 11. If `(P, λ)` satisfies the LMI (3.9),
`(x⋆, u⋆, z⋆)` is a fixed point of (3.7), `ρ > 0`, and `x, u, z` satisfy (3.7)
(`x_{k+1} = Âx_k + B̂u_k`, `z_k = Ĉx_k + D̂u_k`), then for every `k ≥ 0`
`ρ^{-2k+2}(x_k − x⋆)ᵀP(x_k − x⋆) − ρ²(x₀ − x⋆)ᵀP(x₀ − x⋆)
  + λ ∑_{t=0}^{k-1} ρ^{-2t}(z_t − z⋆)ᵀM(z_t − z⋆) ≤ 0`. -/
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
  have hstep : ∀ k : ℕ,
      qf P (x (k + 1) - xs) - ρ ^ 2 * qf P (x k - xs) +
        lam * qf M (z k - zs) ≤ 0 := by
    intro k
    have h := iqc_step A B C Ψ M P lam ρ hLMI xs us zs hxs hzs (x k) (u k)
    simpa only [← hx k, ← hz k] using h
  have hb := weighted_telescope (ρ ^ 2) (pow_pos hρ 2)
    (fun k => qf P (x k - xs)) (fun k => qf M (z k - zs)) lam hstep
  intro k
  have hk := hb k
  rw [rho_weight ρ hρ k] at hk
  simpa only [← pow_mul] using hk

#print axioms solution
