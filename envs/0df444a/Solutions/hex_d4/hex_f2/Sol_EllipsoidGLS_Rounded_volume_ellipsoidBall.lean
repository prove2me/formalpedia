-- Prove2me | solution 1 for EllipsoidGLS.Rounded.volume_ellipsoidBall
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:24.452219+00:00
-- url     : https://prove2.me/submissions/51c2343f-aa8d-4657-8d73-6edfdd36ed1b

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run

open Matrix

theorem vol_congr_quad {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (u : Fin n → ℝ) :
    (M *ᵥ u) ⬝ᵥ (M * A * Mᵀ)⁻¹ *ᵥ (M *ᵥ u) = u ⬝ᵥ A⁻¹ *ᵥ u := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have h1 : M⁻¹ *ᵥ (M *ᵥ u) = u := by rw [mulVec_mulVec, hMM, one_mulVec]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec,
    ← mulVec_mulVec, h1, dotProduct_mulVec, vecMul_transpose, h1]

theorem vol_ball_congr {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.det ≠ 0) (z z' : Fin n → ℝ) :
    MeasureTheory.volume (LinearOptimization.ellipsoid z' (M * A * Mᵀ)) =
      ENNReal.ofReal |M.det| * MeasureTheory.volume (LinearOptimization.ellipsoid z A) := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMM' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hset : LinearOptimization.ellipsoid z' (M * A * Mᵀ) =
      (fun w => w + z') '' (Matrix.toLin' M ''
        ((fun y => y + -z) '' LinearOptimization.ellipsoid z A)) := by
    ext x
    simp only [Set.mem_image, LinearOptimization.ellipsoid, Set.mem_ofPred_eq,
      Matrix.toLin'_apply]
    constructor
    · intro hx
      refine ⟨M *ᵥ (M⁻¹ *ᵥ (x - z')), ⟨M⁻¹ *ᵥ (x - z'), ⟨M⁻¹ *ᵥ (x - z') + z, ?_, ?_⟩, rfl⟩, ?_⟩
      · rw [add_sub_cancel_right, ← vol_congr_quad A M hM, mulVec_mulVec, hMM', one_mulVec]
        exact hx
      · simp
      · rw [mulVec_mulVec, hMM', one_mulVec]; abel
    · rintro ⟨w, ⟨u, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      have := vol_congr_quad A M hM (y + -z)
      simp only [add_sub_cancel_right]
      rw [this]; simpa [sub_eq_add_neg] using hy
  rw [hset, Set.image_add_right, MeasureTheory.measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    Set.image_add_right, MeasureTheory.measure_preimage_add_right]

theorem vol_unit_mem {n : ℕ} (x : Fin n → ℝ) :
    x ∈ LinearOptimization.ellipsoid (0 : Fin n → ℝ) ((1 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
      ↔ x ⬝ᵥ x ≤ 1 := by
  simp [LinearOptimization.ellipsoid]

theorem solution {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    0 < EllipsoidGLS.Rounded.unitBallVol n ∧
      MeasureTheory.volume (LinearOptimization.ellipsoidBall z ρ) =
        ENNReal.ofReal (ρ ^ n * EllipsoidGLS.Rounded.unitBallVol n) := by
  set U := LinearOptimization.ellipsoid (0 : Fin n → ℝ)
    ((1 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) with hU
  have hV : EllipsoidGLS.Rounded.unitBallVol n = (MeasureTheory.volume U).toReal := rfl
  have hfin : MeasureTheory.volume U ≠ ⊤ := by
    refine ne_top_of_le_ne_top (MeasureTheory.measure_closedBall_lt_top (x := (0 : Fin n → ℝ)) (r := 1)).ne
      (MeasureTheory.measure_mono ?_)
    intro x hx
    rw [hU, vol_unit_mem] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have hi : x i * x i ≤ x ⬝ᵥ x := by
      unfold dotProduct
      exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [abs_mul_abs_self (x i), abs_nonneg (x i)]
  have hpos : MeasureTheory.volume U ≠ 0 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine (ne_of_gt (lt_of_lt_of_le (Metric.measure_closedBall_pos MeasureTheory.volume
      (0 : Fin n → ℝ) (one_div_pos.mpr hn')) (MeasureTheory.measure_mono ?_)))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [hU, vol_unit_mem]
    have hb : ∀ i, x i * x i ≤ (1 / (n : ℝ)) * (1 / n) := by
      intro i
      have h1 : |x i| ≤ 1 / n := by
        have := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at this
        linarith
      nlinarith [abs_mul_abs_self (x i), abs_nonneg (x i)]
    calc x ⬝ᵥ x = ∑ i, x i * x i := rfl
      _ ≤ ∑ _i : Fin n, (1 / (n : ℝ)) * (1 / n) := Finset.sum_le_sum fun i _ => hb i
      _ = 1 / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      _ ≤ 1 := by
        rw [div_le_one hn']; exact_mod_cast hn
  refine ⟨by rw [hV]; exact ENNReal.toReal_pos hpos hfin, ?_⟩
  have hM : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).det = ρ ^ n := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hmat : ρ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) * ((1 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ := by
    simp [Matrix.transpose_smul, smul_smul, pow_two]
  unfold LinearOptimization.ellipsoidBall
  rw [hmat, vol_ball_congr _ _ (by simp [hM, hρ.ne']) 0 z, hM, ← hU, hV,
    abs_of_pos (pow_pos hρ n), ENNReal.ofReal_mul (pow_pos hρ n).le,
    ENNReal.ofReal_toReal hfin]
