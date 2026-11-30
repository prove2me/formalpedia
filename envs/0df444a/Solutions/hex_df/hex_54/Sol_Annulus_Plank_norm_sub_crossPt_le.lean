-- Prove2me | solution 1 for Annulus.Plank.norm_sub_crossPt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:26.043274+00:00
-- url     : https://prove2.me/submissions/55e0ef78-4849-493e-892b-e89c9ca4a6a0

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Theorems.hex_81.hex_48.Thm_Annulus_inner_decomp
public import Theorems.hex_49.hex_bd.Thm_Annulus_Plank_abs_inner_n_le
public import Theorems.hex_ac.hex_46.Thm_Annulus_Plank_crossPt_mem_left
public import Theorems.hex_91.hex_ff.Thm_Annulus_Plank_crossPt_mem_right
public import Theorems.hex_fe.hex_f8.Thm_Annulus_Plank_mem_centerLine
public import Theorems.hex_9e.hex_a8.Thm_Annulus_Plank_sin_ang_pos


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution {P Q : Plank} (h : P.ang Q ≠ 0) {x : Plane} {δ : ℝ}
    (hP : |inner ℝ x P.n - P.mid| ≤ δ) (hQ : |inner ℝ x Q.n - Q.mid| ≤ δ) :
    ‖x - P.crossPt Q‖ ≤ δ + 2 * δ / |inner ℝ (J P.n) Q.n| := by
  have hs := P.sin_ang_pos h
  set c := P.crossPt Q
  set d := x - c
  have hdP : inner ℝ d P.n = inner ℝ x P.n - P.mid := by
    rw [inner_sub_left, mem_centerLine.1 (crossPt_mem_left P Q)]
  have hdQ : inner ℝ d Q.n = inner ℝ x Q.n - Q.mid := by
    rw [inner_sub_left, mem_centerLine.1 (crossPt_mem_right h)]
  have hdec := inner_decomp P.norm_n d Q.n
  have hc : |inner ℝ P.n Q.n| ≤ 1 := P.abs_inner_n_le Q
  have h1 : |inner ℝ d (J P.n)| * |inner ℝ (J P.n) Q.n| ≤ 2 * δ := by
    rw [← abs_mul]
    have : inner ℝ d (J P.n) * inner ℝ (J P.n) Q.n =
        inner ℝ d Q.n - inner ℝ d P.n * inner ℝ P.n Q.n := by linarith
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, hdP, hdQ]
    have : |inner ℝ x P.n - P.mid| * |inner ℝ P.n Q.n| ≤ δ := by
      calc _ ≤ |inner ℝ x P.n - P.mid| * 1 := by gcongr
        _ ≤ δ := by linarith
    linarith
  have h2 : |inner ℝ d (J P.n)| ≤ 2 * δ / |inner ℝ (J P.n) Q.n| := by
    rw [le_div_iff₀ hs]; exact h1
  have h3 : ‖d‖ ≤ |inner ℝ d P.n| + |inner ℝ d (J P.n)| := by
    conv_lhs => rw [decomp_frame P.norm_n d]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, P.norm_n, norm_J, P.norm_n, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]
  rw [hdP] at h3
  linarith
end Annulus.Plank
