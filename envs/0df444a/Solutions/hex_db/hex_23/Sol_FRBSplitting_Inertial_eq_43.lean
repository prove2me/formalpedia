-- Prove2me | solution 1 for FRBSplitting.Inertial.eq_43
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:59.905236+00:00
-- url     : https://prove2.me/submissions/0139983d-069f-4276-a895-43938d12cf64

import Mathlib
import Definitions.hex_a9.hex_a1.Def_ThreeOpSplitting_Accel_MonotoneOperators
import Definitions.hex_30.hex_76.Def_FRBSplitting_Inertial_Setting

open InnerProductSpace ThreeOpSplitting.Accel FRBSplitting.Inertial

private lemma change_shift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : H → H} {c K : ℝ} (ρ : ℝ) (hc : IsLipschitzOp K (shiftOp B c)) :
    IsLipschitzOp (K + |c - ρ|) (shiftOp B ρ) := by
  intro x y
  have hdiff : shiftOp B ρ x - shiftOp B ρ y =
      (shiftOp B c x - shiftOp B c y) + (c - ρ) • (x - y) := by
    simp only [shiftOp, sub_smul, smul_sub]
    abel
  rw [hdiff, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hc x y) ?_)
  rw [norm_smul, Real.norm_eq_abs]

private lemma center_cocoercive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : H → H} {L : ℝ} (hL : 0 < L) (hc : IsCocoercive L⁻¹ B) :
    IsLipschitzOp (L / 2) (shiftOp B (L / 2)) := by
  intro x y
  have h := (inv_mul_le_iff₀ hL).mp (hc x y)
  apply le_of_sq_le_sq _ (by positivity)
  simp only [shiftOp]
  rw [sub_sub_sub_comm, ← smul_sub, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < L / 2)]
  linarith only [h]

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : H → H) (L α β lam : ℝ)
    (hBm : IsMonotoneFun B)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam : 0 < lam) (hL : 0 < L)
    (hcase : (IsLipschitzOp L B ∧
        lam < min ((2 - β - α * β - 2 * α) / (2 * L)) ((1 - α - α * β) / (β * L))) ∨
      (IsCocoercive L⁻¹ B ∧ α < (2 - β) / (2 + β) ∧
        lam < min ((2 - β - α * β + 2 * α) / (2 * L)) ((1 - α + α * β) / (β * L)))) :
    ∃ L' : ℝ, IsLipschitzOp L' (shiftOp B (α / lam)) ∧
      0 < min ((2 - β * (1 + α)) / 2) ((1 - α) / β) - lam * L' := by
  have hρ : lam * (α / lam) = α := mul_div_cancel₀ _ hlam.ne'
  rcases hcase with ⟨hb, hs⟩ | ⟨hc, ha, hs⟩
  · have h0 : IsLipschitzOp L (shiftOp B 0) := by
      intro x y
      simpa [shiftOp] using hb x y
    have hlip := change_shift (α / lam) h0
    rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg hα0 hlam.le)] at hlip
    refine ⟨_, hlip, ?_⟩
    rw [lt_min_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at hs
    rw [sub_pos, mul_add, hρ, lt_min_iff, lt_div_iff₀ (by norm_num), lt_div_iff₀ hβ0]
    constructor <;> linarith only [hs.1, hs.2]
  · refine ⟨_, change_shift (α / lam) (center_cocoercive hL hc), ?_⟩
    rw [sub_pos, lt_min_iff, lt_div_iff₀ (by norm_num), lt_div_iff₀ hβ0]
    rcases le_total 0 (L / 2 - α / lam) with h | h
    · rw [lt_min_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at hs
      rw [abs_of_nonneg h, mul_add, mul_sub, hρ]
      constructor <;> linarith only [hs.1, hs.2]
    · rw [lt_div_iff₀ (by positivity)] at ha
      rw [abs_of_nonpos h, mul_add, mul_neg, mul_sub, hρ]
      constructor <;> linarith only [ha, mul_lt_mul_of_pos_right hα1 hβ0]
