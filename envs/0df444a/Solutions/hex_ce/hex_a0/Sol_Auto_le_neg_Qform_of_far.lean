-- Prove2me | solution 1 for Auto.le_neg_Qform_of_far
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:23:36.338895+00:00
-- url     : https://prove2.me/submissions/348598e7-673c-4f43-a4aa-7e078bd8ab01

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_c0.hex_36.Thm_Auto_Qform_Phi_sub

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {w r t u r' t' u' : ℝ} (hw : 0 < w)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (hr' : 1 ≤ r') (hr'2 : r' ≤ 2)
    (hu : |u| ≤ w ^ 2) (hu' : |u'| ≤ w ^ 2) (htt : 10 * w ≤ |t - t'|) :
    98 * w ^ 2 ≤ -Qform (Phi r t u - Phi r' t' u') := by
  rw [Qform_Phi_sub]
  obtain ⟨hua, hub⟩ := abs_le.mp hu
  obtain ⟨hu'a, hu'b⟩ := abs_le.mp hu'
  have hsq : 100 * w ^ 2 ≤ (t - t') ^ 2 := by
    have h0 : (0:ℝ) ≤ 10 * w := by linarith
    have habs := abs_nonneg (t - t')
    nlinarith [sq_abs (t - t'), htt, h0]
  have hrr : 1 ≤ r * r' := by nlinarith
  have hA : 100 * w ^ 2 ≤ r * r' * (t - t') ^ 2 := by
    have hge : (0:ℝ) ≤ (r * r' - 1) * (t - t') ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith [hge, hsq]
  have hB : |(r - r') * (u - u')| ≤ 2 * w ^ 2 := by
    rw [abs_mul]
    obtain ⟨hua, hub⟩ := abs_le.mp hu
    obtain ⟨hu'a, hu'b⟩ := abs_le.mp hu'
    have h1 : |r - r'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : |u - u'| ≤ 2 * w ^ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (r - r'), abs_nonneg (u - u'), h1, h2]
  obtain ⟨hBa, hBb⟩ := abs_le.mp hB
  linarith
end Auto
