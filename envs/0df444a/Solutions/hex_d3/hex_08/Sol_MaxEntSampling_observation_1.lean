-- Prove2me | solution 1 for MaxEntSampling.observation_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:25:40.392593+00:00
-- url     : https://prove2.me/submissions/05deab3b-4967-4218-8d8b-3ff74c3a334f

import Mathlib
import Definitions.hex_56.hex_ca.Def_PropVolSampling_Reduction_Model
import Definitions.hex_3b.hex_41.Def_MaxEntSampling_detTop

open Matrix Finset Polynomial

open PropVolSampling.Reduction

theorem solution {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (s : ℕ) (hs1 : 1 ≤ s)
    (hsd : s ≤ d) (S : Finset (Fin n)) (hS : S.card = s) :
    ((Vᵀ * V).submatrix (Subtype.val : S → Fin n) Subtype.val).det =
      MaxEntSampling.detTop s (gram V S) := by
  set B := colSub V S with hBdef
  have hsub : (Vᵀ * V).submatrix (Subtype.val : S → Fin n) Subtype.val = Bᵀ * B := by
    ext i j; simp [B, colSub, Matrix.mul_apply]
  have hG : gram V S = B * Bᵀ := rfl
  have hpsd : (B * Bᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
  have hH := hpsd.1
  set lam : Fin d → ℝ := MaxEntSampling.eigDesc (B * Bᵀ) with hlam
  have hlam_eq : ∀ i, lam i = hH.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i) := by
    intro i; simp only [lam, MaxEntSampling.eigDesc]; rw [dif_pos hH]
  let e : Fin d ≃ Fin d :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin d))
  have heig : ∀ i, hH.eigenvalues i = lam (e i) := by
    intro i; rw [hlam_eq]; simp [e, Matrix.IsHermitian.eigenvalues]
  have hnn : ∀ i, 0 ≤ lam i := by
    intro i; have := hpsd.eigenvalues_nonneg (e.symm i); rw [heig] at this; simpa using this
  have hanti : Antitone lam := by
    intro i j hij; rw [hlam_eq, hlam_eq]; exact hH.eigenvalues₀_antitone (by simpa using hij)
  have hcard : Fintype.card {i // lam i ≠ 0} ≤ s := by
    have h1 := hH.rank_eq_card_non_zero_eigs
    have h2 : (B * Bᵀ).rank ≤ s :=
      (rank_mul_le_left _ _).trans (by simpa [hS] using rank_le_card_width B)
    have h3 : Fintype.card {i // hH.eigenvalues i ≠ 0} = Fintype.card {i // lam i ≠ 0} :=
      Fintype.card_congr (e.subtypeEquiv (fun i => by rw [heig]))
    omega
  have hzero : ∀ i : Fin d, s ≤ i.val → lam i = 0 := by
    intro i hi
    by_contra h
    have hpos : 0 < lam i := lt_of_le_of_ne (hnn i) (Ne.symm h)
    let f : Fin (i.val + 1) → {j // lam j ≠ 0} := fun k => ⟨⟨k.val, by have := k.2; omega⟩, by
      have := hanti (show (⟨k.val, by have := k.2; omega⟩ : Fin d) ≤ i by
        rw [Fin.le_def]; have := k.2; simp only; omega)
      exact ne_of_gt (lt_of_lt_of_le hpos this)⟩
    have hf : Function.Injective f := by
      intro a b h; simp [f] at h; exact Fin.ext h
    have := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at this
    omega
  have hchar1 : (B * Bᵀ).charpoly = ∏ i, (X - C (lam i)) := by
    rw [hH.charpoly_eq]
    simp only [heig, RCLike.ofReal_real_eq_id, id]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  have hchar2 : (B * Bᵀ).charpoly = X ^ (d - s) * (Bᵀ * B).charpoly := by
    rw [charpoly_mul_comm_of_le] <;> simp [hS, hsd]
  have hcardlt : (univ.filter (fun i : Fin d => i.val < s)).card = s := by
    rw [Fin.card_filter_val_lt]; omega
  have hsplit : ∏ i, (X - C (lam i)) =
      (∏ i ∈ univ.filter (fun i : Fin d => i.val < s), (X - C (lam i))) * X ^ (d - s) := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin d => i.val < s)]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => (X : ℝ[X]))
      (fun i hi => by simp at hi; simp [hzero i hi])]
    rw [prod_const]; congr 1
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
      (p := fun i : Fin d => i.val < s)
    simp only [card_univ, Fintype.card_fin] at this
    omega
  have hcp : (Bᵀ * B).charpoly = ∏ i ∈ univ.filter (fun i : Fin d => i.val < s), (X - C (lam i)) := by
    have h := hchar2.symm.trans (hchar1.trans hsplit)
    rw [mul_comm _ (X ^ (d - s))] at h
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h
  rw [hsub, MaxEntSampling.detTop, hG, det_eq_sign_charpoly_coeff, hcp, coeff_zero_eq_eval_zero,
    eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  rw [Finset.prod_neg, hcardlt]
  simp only [Fintype.card_coe, hS]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp [lam]
