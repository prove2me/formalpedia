-- Prove2me | solution 1 for GlobalTheory.mem_closure_rat_symplectic_of_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:50.114315+00:00
-- url     : https://prove2.me/submissions/fff401c3-f52a-4709-bb86-b52bad4b4b60

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
import Theorems.hex_31.hex_b6.Thm_GlobalTheory_map_ratCast_inv
import Theorems.hex_aa.hex_04.Thm_GlobalTheory_denseRange_map_ratCast
import Theorems.hex_73.hex_3b.Thm_GlobalTheory_cayley_mem_symplecticGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]
namespace GlobalTheory
theorem _root_.solution (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hγ : γ ∈ symplecticGroup l ℝ) (hd : (1 + γ).det ≠ 0) :
    γ ∈ closure {A : Matrix (l ⊕ l) (l ⊕ l) ℝ | A ∈ symplecticGroup l ℝ ∧
      ∃ B : Matrix (l ⊕ l) (l ⊕ l) ℚ, B.map (Rat.castHom ℝ) = A} := by
  have hu : IsUnit (1 + γ).det := isUnit_iff_ne_zero.2 hd
  set P := (1 + γ)⁻¹ with hP
  have hP1 : (1 + γ) * P = 1 := mul_nonsing_inv _ hu
  set X₀ := (1 - γ) * P with hX₀
  have hJ : J l ℝ * J l ℝ = -1 := J_squared l ℝ
  have hγ' : γᵀ * J l ℝ * γ = J l ℝ := SymplecticGroup.mem_iff'.1 hγ
  have hlie : X₀ᵀ * J l ℝ + J l ℝ * X₀ = 0 := by
    have h1 : (1 - γ)ᵀ * J l ℝ * (1 + γ) + (1 + γ)ᵀ * J l ℝ * (1 - γ) = 0 := by
      simp only [transpose_sub, transpose_add, transpose_one, sub_mul, add_mul, mul_sub, mul_add,
        one_mul, mul_one, hγ']
      abel
    calc X₀ᵀ * J l ℝ + J l ℝ * X₀
        = X₀ᵀ * J l ℝ * ((1 + γ) * P) + ((1 + γ) * P)ᵀ * J l ℝ * X₀ := by rw [hP1]; simp
      _ = Pᵀ * ((1 - γ)ᵀ * J l ℝ * (1 + γ) + (1 + γ)ᵀ * J l ℝ * (1 - γ)) * P := by
        rw [Matrix.mul_add Pᵀ, Matrix.add_mul (Pᵀ * _) _ P]
        simp only [hX₀, transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp
  have hplus : 1 + X₀ = (2 : ℝ) • P := by
    calc 1 + X₀ = (1 + γ) * P + (1 - γ) * P := by rw [hP1]
      _ = (2 : ℝ) • P := by
        simp only [add_mul, sub_mul, one_mul, two_smul]; abel
  have hminus : 1 - X₀ = γ * ((2 : ℝ) • P) := by
    calc 1 - X₀ = (1 + γ) * P - (1 - γ) * P := by rw [hP1]
      _ = γ * ((2 : ℝ) • P) := by
        simp only [add_mul, sub_mul, one_mul, two_smul, mul_add]; abel
  have hdet : (1 + X₀).det ≠ 0 := by
    rw [hplus, det_smul]
    refine mul_ne_zero (by positivity) ?_
    have := congrArg det hP1
    rw [det_mul, det_one] at this
    exact right_ne_zero_of_mul_eq_one this
  let Φ : Matrix (l ⊕ l) (l ⊕ l) ℝ → Matrix (l ⊕ l) (l ⊕ l) ℝ :=
    fun T => -(J l ℝ * (T + Tᵀ))
  have hΦ : Continuous Φ := by
    refine (Continuous.matrix_mul continuous_const (continuous_id.add ?_)).neg
    exact continuous_id.matrix_transpose
  let T₀ : Matrix (l ⊕ l) (l ⊕ l) ℝ := (1 / 2 : ℝ) • (J l ℝ * X₀)
  have hT₀ : Φ T₀ = X₀ := by
    have e : X₀ᵀ * J l ℝ = - (J l ℝ * X₀) := eq_neg_of_add_eq_zero_left hlie
    have e2 : T₀ᵀ = T₀ := by
      simp only [T₀, transpose_smul, transpose_mul, J_transpose, Matrix.mul_neg, e, neg_neg]
    have e3 : T₀ + T₀ = J l ℝ * X₀ := by
      simp only [T₀, ← add_smul]; norm_num
    simp only [Φ, e2, e3, ← Matrix.mul_assoc, hJ]; simp
  have hΦlie : ∀ T, (Φ T)ᵀ * J l ℝ + J l ℝ * Φ T = 0 := by
    intro T
    simp only [Φ, transpose_neg, transpose_mul, transpose_add, transpose_transpose, J_transpose,
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc, hJ]
    simp only [← Matrix.mul_assoc, hJ]
    simp only [Matrix.mul_neg, Matrix.neg_mul, mul_one, one_mul, neg_neg]
    abel
  let U : Set (Matrix (l ⊕ l) (l ⊕ l) ℝ) := {T | (1 + Φ T).det ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne_fun (continuous_const.add hΦ).matrix_det continuous_const
  have hT₀U : T₀ ∈ U := by simpa [U, hT₀] using hdet
  have hcl := (denseRange_map_ratCast (n := l ⊕ l)).open_subset_closure_inter hU hT₀U
  let F : Matrix (l ⊕ l) (l ⊕ l) ℝ → Matrix (l ⊕ l) (l ⊕ l) ℝ :=
    fun T => (1 - Φ T) * (1 + Φ T)⁻¹
  have hF : ContinuousAt F T₀ := by
    have h1 : ContinuousAt (fun T => (1 + Φ T)⁻¹) T₀ := by
      refine ContinuousAt.comp (f := fun T => 1 + Φ T) (continuousAt_matrix_inv _ ?_)
        (continuous_const.add hΦ).continuousAt
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hT₀U
    exact (continuous_const.sub hΦ).continuousAt.mul h1
  have hF₀ : F T₀ = γ := by
    simp only [F, hT₀]
    rw [hminus, ← hplus, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), mul_one]
  rw [← hF₀]
  refine hF.continuousWithinAt.mem_closure hcl ?_
  rintro T ⟨hT, B, rfl⟩
  refine ⟨cayley_mem_symplecticGroup _ (hΦlie _) hT, ?_⟩
  refine ⟨(1 - -(J l ℚ * (B + Bᵀ))) * (1 + -(J l ℚ * (B + Bᵀ)))⁻¹, ?_⟩
  have hm : (-(J l ℚ * (B + Bᵀ))).map (Rat.castHom ℝ) = Φ (B.map (Rat.castHom ℝ)) := by
    simp only [Φ]
    rw [Matrix.map_neg _ (map_neg _), Matrix.map_mul, Matrix.map_add _ (map_add _), transpose_map, map_J]
  simp only [F]
  rw [Matrix.map_mul, map_ratCast_inv, Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), hm,
    Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory
