-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.fieldB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:44:32.242028+00:00
-- url     : https://prove2.me/submissions/53a5b685-b226-4fd9-a7ab-fb7cd64e14d7

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA
import Theorems.hex_1b.hex_92.Thm_PositivityTheory_Rg_Rsw_L_LGenK_det_prod_transvec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution {K : Type} [Field K] (c d X Y : Matrix n n K) (h : c * X + d * Y = 1) :
    ∃ B : Matrix n n K, (d + c * B).det ≠ 0 := by
  obtain ⟨L, L', D, hD⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal d
  set P := (L.map TransvectionStruct.toMatrix).prod with hPdef
  set Q := (L'.map TransvectionStruct.toMatrix).prod with hQdef
  have hP : P.det = 1 := det_prod_transvec L
  have hQ : Q.det = 1 := det_prod_transvec L'
  have hPu : IsUnit P.det := by rw [hP]; exact isUnit_one
  have hQu : IsUnit Q.det := by rw [hQ]; exact isUnit_one
  set E' : Matrix n n K := diagonal fun j => 1 - D j * (D j)⁻¹ with hE'
  set N := P * c * X * P⁻¹ with hNdef
  refine ⟨X * P⁻¹ * E' * Q⁻¹, ?_⟩
  have hM : P * (d + c * (X * P⁻¹ * E' * Q⁻¹)) * Q = diagonal D + N * E' := by
    rw [Matrix.mul_add, Matrix.add_mul, hD]
    congr 1
    simp only [hNdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQu, Matrix.mul_one]
  have hPd : P * d = diagonal D * Q⁻¹ := by
    rw [← hD]; simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQu]
  have hN : ∀ i j, D i = 0 → N i j = (1 : Matrix n n K) i j := by
    intro i j hi
    have h1 : N + P * d * Y * P⁻¹ = 1 := by
      calc N + P * d * Y * P⁻¹ = P * (c * X + d * Y) * P⁻¹ := by
              simp [hNdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h, Matrix.mul_one, Matrix.mul_nonsing_inv _ hPu]
    have h2 : (P * d * Y * P⁻¹) i j = 0 := by
      rw [hPd, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul, hi, zero_mul]
    have := congrFun (congrFun h1 i) j
    rw [Matrix.add_apply, h2, add_zero] at this
    exact this
  intro hdet
  have hM0 : (diagonal D + N * E').det = 0 := by
    rw [← hM, det_mul, det_mul, hdet]; simp
  obtain ⟨p, hp0, hp⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hM0
  apply hp0
  have hME : ∀ i j, (diagonal D + N * E') i j = (if i = j then D i else 0) + N i j * (1 - D j * (D j)⁻¹) := by
    intro i j
    rw [Matrix.add_apply, hE', Matrix.mul_diagonal, Matrix.diagonal_apply]
  have hpj : ∀ j, ∑ i, p i * ((if i = j then D i else 0) + N i j * (1 - D j * (D j)⁻¹)) = 0 := by
    intro j
    have := congrFun hp j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [hME]
  have h1 : ∀ j, D j ≠ 0 → p j = 0 := by
    intro j hj
    have := hpj j
    simp only [mul_inv_cancel₀ hj, sub_self, mul_zero, add_zero, mul_ite, mul_zero] at this
    rw [Finset.sum_ite_eq' Finset.univ j] at this
    simpa [hj] using this
  funext j
  by_cases hj : D j = 0
  · have := hpj j
    have e : ∀ i, p i * ((if i = j then D i else 0) + N i j * (1 - D j * (D j)⁻¹)) = p i * (1 : Matrix n n K) i j := by
      intro i
      rw [hj, zero_mul, sub_zero, mul_one]
      by_cases hi : D i = 0
      · rw [hN i j hi]
        split_ifs with hij
        · subst hij; simp [hi]
        · simp
      · rw [h1 i hi]; simp
    rw [Finset.sum_congr rfl fun i _ => e i] at this
    simpa [Matrix.one_apply] using this
  · exact h1 j hj
end PositivityTheory.Rg.Rsw.L.LGenK
