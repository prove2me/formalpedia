-- Prove2me | solution 1 for P2M_GlobalTheory_T_posSemidef_det_le_prod_diag__67146fd2a554
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T06:21:33.569381+00:00
-- url     : https://prove2.me/submissions/ee76cff2-d4f1-488f-ad35-2d3c627f692c

import Mathlib
set_option maxHeartbeats 400000

open IsLocalRing

namespace P2MHad

open scoped Matrix

lemma row_zero_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) {i : n} (hi : G i i = 0) (j : n) : G i j = 0 := by
  by_contra hne
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hG).2
  by_cases hji : j = i
  · exact hne (hji ▸ hi)
  have hsym : G j i = G i j := by
    have h2 := hG.1.apply i j
    simpa using h2
  set t : ℝ := -(G j j + 1) / (2 * G i j) with ht
  have := hq (Pi.single j 1 + Pi.single i t)
  simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single, hi, hsym] at this
  have h3 : t * G i j = -(G j j + 1) / 2 := by
    rw [ht]; field_simp
  linarith

lemma det_le_prod_diag {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) : G.det ≤ ∏ i, G i i := by
  by_cases hz : ∃ i, G i i = 0
  · obtain ⟨i, hi⟩ := hz
    have h0 : G.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i (row_zero_of_diag_zero hG hi)
    rw [h0]
    exact Finset.prod_nonneg (fun k _ => hG.diag_nonneg)
  · have hpos : ∀ i, 0 < G i i := fun i =>
      lt_of_le_of_ne hG.diag_nonneg (Ne.symm (not_exists.mp hz i))
    set d : n → ℝ := fun i => (Real.sqrt (G i i))⁻¹ with hd
    set D : Matrix n n ℝ := Matrix.diagonal d with hD
    set G' : Matrix n n ℝ := D * G * D with hG'
    have hDh : Dᴴ = D := by simp [hD]
    have hP : G'.PosSemidef := by
      have := hG.conjTranspose_mul_mul_same D
      rwa [hDh] at this
    have hdd : ∀ i, d i * d i = (G i i)⁻¹ := by
      intro i
      simp only [hd]
      rw [← mul_inv, Real.mul_self_sqrt (hpos i).le]
    have hdiag : ∀ i, G' i i = 1 := by
      intro i
      simp only [hG', hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have : d i * G i i * d i = (d i * d i) * G i i := by ring
      rw [this, hdd, inv_mul_cancel₀ (hpos i).ne']
    have htr : G'.trace = Fintype.card n := by
      simp [Matrix.trace, hdiag]
    have hdet1 : G'.det ≤ 1 := by
      have h1 := hP.1.det_eq_prod_eigenvalues
      have h2 := hP.1.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id] at h1 h2
      have hs : ∑ i, (hP.1.eigenvalues i - 1) = 0 := by
        rw [Finset.sum_sub_distrib, ← h2, htr]; simp
      rw [h1]
      calc ∏ i, hP.1.eigenvalues i ≤ ∏ i, Real.exp (hP.1.eigenvalues i - 1) := by
            apply Finset.prod_le_prod
            · intro i _; exact hP.eigenvalues_nonneg i
            · intro i _
              have := Real.add_one_le_exp (hP.1.eigenvalues i - 1)
              linarith
        _ = Real.exp (∑ i, (hP.1.eigenvalues i - 1)) := (Real.exp_sum _ _).symm
        _ = 1 := by rw [hs]; simp
    have hdetG' : G'.det = (∏ i, (G i i)⁻¹) * G.det := by
      simp only [hG', Matrix.det_mul, hD, Matrix.det_diagonal]
      have : ∏ i, (G i i)⁻¹ = (∏ i, d i) * ∏ i, d i := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ => (hdd i).symm)
      rw [this]; ring
    have hprod : 0 < ∏ i, G i i := Finset.prod_pos (fun i _ => hpos i)
    rw [hdetG', Finset.prod_inv_distrib] at hdet1
    have := (inv_mul_le_iff₀ hprod).mp hdet1
    linarith

end P2MHad

theorem solution : ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℝ), G.PosSemidef → G.det ≤ ∏ i, G i i :=
  fun _ _ hG => P2MHad.det_le_prod_diag hG
