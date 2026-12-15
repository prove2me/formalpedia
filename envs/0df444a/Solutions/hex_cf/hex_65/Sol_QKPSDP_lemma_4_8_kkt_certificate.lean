-- Prove2me | solution 1 for QKPSDP.lemma_4_8_kkt_certificate
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:52:45.58918+00:00
-- url     : https://prove2.me/submissions/627bedff-a311-4f13-903f-1559d28f7441

import Mathlib
import Definitions.hex_b6.hex_8b.Def_QKPSDP_Assumption1
import Definitions.hex_79.hex_c1.Def_QKPSDP_K
import Definitions.hex_03.hex_d5.Def_QKPSDP_KKT1
import Definitions.hex_ca.hex_6d.Def_QKPSDP_IsGlobalOptSQKE

open Matrix

open scoped MatrixOrder in
theorem qkpsdp_kkt_sqrt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, P = Bᵀ * B := by
  refine ⟨CFC.sqrt P, ?_⟩
  have hs : IsSelfAdjoint (CFC.sqrt P) := (CFC.sqrt_nonneg P).isSelfAdjoint
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, hs.star_eq,
    CFC.sqrt_mul_sqrt_self P hP.nonneg]

theorem qkpsdp_kkt_key {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x x' : Fin n → ℝ)
    (X' : Matrix (Fin n) (Fin n) ℝ)
    (hY : (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit x') (replicateCol Unit x')
      X').PosSemidef) :
    0 ≤ (Bᵀ * B * X'ᵀ).trace - 2 * (((Bᵀ * B) *ᵥ x) ⬝ᵥ x') + ((Bᵀ * B) *ᵥ x) ⬝ᵥ x := by
  have hk : ∀ k, 0 ≤ (B k ⬝ᵥ x) ^ 2 - 2 * (B k ⬝ᵥ x) * (B k ⬝ᵥ x') + B k ⬝ᵥ (X' *ᵥ B k) := by
    intro k
    have := hY.dotProduct_mulVec_nonneg (Sum.elim (fun _ => -(B k ⬝ᵥ x)) (B k))
    simp [Fintype.sum_sum_type, dotProduct, mulVec] at this
    simp only [dotProduct, mulVec, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib] at this ⊢
    have e : ∑ i, B k i * (x' i * ∑ j, B k j * x j) = (∑ j, B k j * x j) * ∑ i, B k i * x' i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, x' i * B k i = ∑ i, B k i * x' i := Finset.sum_congr rfl fun i _ => by ring
    rw [e, e2] at this
    nlinarith
  have hsum : (Bᵀ * B * X'ᵀ).trace - 2 * (((Bᵀ * B) *ᵥ x) ⬝ᵥ x') + ((Bᵀ * B) *ᵥ x) ⬝ᵥ x =
      ∑ k, ((B k ⬝ᵥ x) ^ 2 - 2 * (B k ⬝ᵥ x) * (B k ⬝ᵥ x') + B k ⬝ᵥ (X' *ᵥ B k)) := by
    have hd : ∀ y z : Fin n → ℝ, ((Bᵀ * B) *ᵥ y) ⬝ᵥ z = ∑ k, (B k ⬝ᵥ y) * (B k ⬝ᵥ z) := by
      intro y z
      rw [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
      rfl
    have ht : (Bᵀ * B * X'ᵀ).trace = ∑ k, B k ⬝ᵥ (X' *ᵥ B k) := by
      rw [trace_mul_cycle, trace_mul_cycle]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [diag, mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hd, hd, ht, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  exact Finset.sum_nonneg fun k _ => hk k

theorem qkpsdp_kkt_feasible {n r : ℕ} [NeZero r] (a : Fin n → ℝ) (τ : ℝ)
    (R : Matrix (Fin n) (Fin r) ℝ) (hR : R ∈ QKPSDP.K a τ) :
    QKPSDP.SQKEFeasible a τ (R *ᵥ QKPSDP.e1 r) (R * Rᵀ) := by
  obtain ⟨h1, h2⟩ := hR
  refine ⟨?_, h2, ?_⟩
  · rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
    exact h1
  · let M : Matrix (Fin r) (Unit ⊕ Fin n) ℝ :=
      Matrix.of fun j s => Sum.elim (fun _ => QKPSDP.e1 r j) (fun i => R i j) s
    have hM : fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit (R *ᵥ QKPSDP.e1 r))
        (replicateCol Unit (R *ᵥ QKPSDP.e1 r)) (R * Rᵀ) = Mᴴ * M := by
      ext (i | i) (j | j) <;>
        simp [M, mul_apply, QKPSDP.e1, Pi.single_apply, mul_comm]
    rw [hM]
    exact posSemidef_conjTranspose_mul_self M

theorem qkpsdp_kkt_obj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (τ : ℝ)
    (μ : Fin n → ℝ) (lam : ℝ) (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : QKPSDP.SQKEFeasible a τ x X) :
    (2 : ℝ) * -(C * Xᵀ).trace =
      ((-(2 : ℝ) • C - (2 : ℝ) • diagonal μ - (2 * lam) • vecMulVec a a) * Xᵀ).trace
        + 2 * ((μ + (lam * τ) • a) ⬝ᵥ x) := by
  obtain ⟨hlin, hdiag, -⟩ := hX
  have hd : (diagonal μ * Xᵀ).trace = μ ⬝ᵥ x := by
    simp only [trace, diag, diagonal_mul, transpose_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [← hdiag]; rfl
  have hv : (vecMulVec a a * Xᵀ).trace = a ⬝ᵥ (X *ᵥ a) := by
    simp only [trace, diag, mul_apply, vecMulVec_apply, transpose_apply, dotProduct, mulVec,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [sub_mul, sub_mul, smul_mul, smul_mul, smul_mul, trace_sub, trace_sub, trace_smul,
    trace_smul, trace_smul, hd, hv, add_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  linear_combination (2 * lam) * hlin

theorem solution {n r : ℕ} [NeZero r] (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsSymm) (a : Fin n → ℝ) (τ : ℝ) (ha : QKPSDP.Assumption1 a τ)
    (R : Matrix (Fin n) (Fin r) ℝ) (hR : R ∈ QKPSDP.K a τ) (μ : Fin n → ℝ) (lam : ℝ)
    (h32 : QKPSDP.KKT1 C a τ R μ lam)
    (h35 : (-(2 : ℝ) • C - (2 : ℝ) • diagonal μ - (2 * lam) • vecMulVec a a).PosSemidef) :
    QKPSDP.IsGlobalOptSQKE C a τ (R *ᵥ QKPSDP.e1 r) (R * Rᵀ) := by
  set P := -(2 : ℝ) • C - (2 : ℝ) • diagonal μ - (2 * lam) • vecMulVec a a with hPdef
  set ν := μ + (lam * τ) • a with hν
  set x := R *ᵥ QKPSDP.e1 r with hx
  have hPR : P * R = -vecMulVec ν (QKPSDP.e1 r) := by
    ext i j
    have := congrFun (congrFun h32 i) j
    simp only [hPdef, hν, Matrix.sub_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.zero_apply, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply] at this ⊢
    linarith
  have hPx : P *ᵥ x = -ν := by
    rw [hx, mulVec_mulVec, hPR]
    ext i
    simp [vecMulVec_apply, mulVec, dotProduct, QKPSDP.e1, Pi.single_apply]
  have hX : (P * (R * Rᵀ)ᵀ).trace = -(ν ⬝ᵥ x) := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hPR, hx]
    simp [trace, mul_apply, vecMulVec_apply, mulVec, dotProduct, QKPSDP.e1, Pi.single_apply]
  have hfeas := qkpsdp_kkt_feasible a τ R hR
  refine ⟨hfeas, fun x' X' hf => ?_⟩
  obtain ⟨B, hB⟩ := qkpsdp_kkt_sqrt P h35
  have h1 := qkpsdp_kkt_obj C a τ μ lam x (R * Rᵀ) hfeas
  have h2 := qkpsdp_kkt_obj C a τ μ lam x' X' hf
  have h3 := qkpsdp_kkt_key B x x' X' hf.2.2
  rw [← hB, hPx] at h3
  rw [← hPdef, ← hν] at h1 h2
  rw [hX] at h1
  simp only [neg_dotProduct] at h3
  nlinarith
