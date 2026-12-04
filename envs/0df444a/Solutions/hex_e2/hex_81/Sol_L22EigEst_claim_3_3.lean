-- Prove2me | solution 1 for L22EigEst.claim_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:46:20.014378+00:00
-- url     : https://prove2.me/submissions/2921a116-0142-4d8a-b35a-21a07064d8af

import Definitions.hex_d7.hex_be.Def_L22EigEst_stackV

open Matrix Polynomial

theorem L22EigEst_claim_3_3_VtV (s n : ℕ) (hs : 1 ≤ s) :
    (L22EigEst.stackV s n)ᵀ * L22EigEst.stackV s n = 1 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  ext i j
  simp only [mul_apply, transpose_apply, L22EigEst.stackV, Fintype.sum_prod_type, one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hs'.le]
    field_simp
  · simp [hij, ite_mul, mul_ite]
    intro h; exact absurd h.symm hij

theorem solution (s n : ℕ) (hs : 1 ≤ s) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    Finset.univ.val.map (L22EigEst.stackV_conj_isHermitian s hA).eigenvalues =
      Finset.univ.val.map hA.eigenvalues + Multiset.replicate ((s - 1) * n) 0 := by
  set V := L22EigEst.stackV s n
  have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin s × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.le_mul_of_pos_left n hs
  have hcp : (V * A * Vᵀ).charpoly = X ^ ((s - 1) * n) * A.charpoly := by
    rw [Matrix.mul_assoc, charpoly_mul_comm_of_le V (A * Vᵀ) hle, Matrix.mul_assoc,
      L22EigEst_claim_3_3_VtV s n hs, Matrix.mul_one]
    congr 2
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.sub_one_mul]
  have h1 := (L22EigEst.stackV_conj_isHermitian s hA).roots_charpoly_eq_eigenvalues
  have h2 := hA.roots_charpoly_eq_eigenvalues
  rw [hcp, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic A).ne_zero),
    roots_X_pow, h2] at h1
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h1
  rw [← h1, add_comm, Multiset.nsmul_singleton]
