-- Prove2me | solution 1 for Auto.aux_reduction_min_scale_third_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:41:18.555048+00:00
-- url     : https://prove2.me/submissions/fe4b5cfc-6707-4ec9-8495-543512ad4337

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_f5.hex_35.Thm_Auto_aux_reduction_min_le_rpow_one_third

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {t lam : ℝ} {h : ℕ}
    (ht : 0 < t) (hlam : 0 < lam)
    (hscale : t / lam ≤ Real.rpow 2 (-(h : ℝ))) (p : ℝ) :
    min 1 (lam⁻¹ * |p|) ≤ Real.rpow 2 (-((h : ℝ) / 3)) *
      Real.rpow (1 + t⁻¹ * |p|) (1 / 3 : ℝ) := by
  let a : ℝ := lam⁻¹ * |p|
  let b : ℝ := t⁻¹ * |p|
  let c : ℝ := Real.rpow 2 (-(h : ℝ))
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity
  have hc : 0 ≤ c := by
    dsimp [c]
    exact Real.rpow_nonneg (by norm_num) _
  have hab : a ≤ c * b := by
    have hid : a = (t / lam) * b := by
      dsimp [a, b]
      field_simp [ne_of_gt ht, ne_of_gt hlam]
    rw [hid]
    exact mul_le_mul_of_nonneg_right hscale hb
  have hmin : min 1 a ≤ Real.rpow a (1 / 3 : ℝ) :=
    aux_reduction_min_le_rpow_one_third ha
  have hroot : Real.rpow a (1 / 3 : ℝ) ≤
      Real.rpow c (1 / 3 : ℝ) * Real.rpow (1 + b) (1 / 3 : ℝ) := by
    calc
      Real.rpow a (1 / 3 : ℝ) ≤ Real.rpow (c * b) (1 / 3 : ℝ) :=
        Real.rpow_le_rpow ha hab (by norm_num)
      _ = Real.rpow c (1 / 3 : ℝ) * Real.rpow b (1 / 3 : ℝ) :=
        Real.mul_rpow hc hb
      _ ≤ Real.rpow c (1 / 3 : ℝ) * Real.rpow (1 + b) (1 / 3 : ℝ) := by
        apply mul_le_mul_of_nonneg_left
        · exact Real.rpow_le_rpow hb (by linarith) (by norm_num)
        · exact Real.rpow_nonneg hc _
  have hcroot : Real.rpow c (1 / 3 : ℝ) =
      Real.rpow 2 (-((h : ℝ) / 3)) := by
    dsimp [c]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  change min 1 a ≤ Real.rpow 2 (-((h : ℝ) / 3)) *
    Real.rpow (1 + b) (1 / 3 : ℝ)
  rw [← hcroot]
  exact hmin.trans hroot
end Auto
