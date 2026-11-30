-- Prove2me | solution 1 for Auto.aux_scaledBracketBump_two_scale_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:19:38.419178+00:00
-- url     : https://prove2.me/submissions/b44a05cc-4450-4b9f-b415-bfb4d49d1d79

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {t s x : ℝ}
    (ht : 0 < t) (hts : t ≤ s) (hst : s ≤ 2 * t) :
    scaledBracketBump 2 s x ≤ 2 * scaledBracketBump 2 t x := by
  have hs : 0 < s := lt_of_lt_of_le ht hts
  have hformula (r : ℝ) (hr : 0 < r) :
      r⁻¹ * (1 + |r⁻¹ * x|)⁻¹ ^ 2 = r / (r + |x|) ^ 2 := by
    have hrne : r ≠ 0 := ne_of_gt hr
    have hsumne : r + |x| ≠ 0 := ne_of_gt
      (add_pos_of_pos_of_nonneg hr (abs_nonneg x))
    have hinnerne : 1 + r⁻¹ * |x| ≠ 0 := ne_of_gt (by positivity)
    rw [abs_mul, abs_inv, abs_of_pos hr]
    field_simp [hrne, hsumne, hinnerne]
  unfold scaledBracketBump
  rw [hformula s hs, hformula t ht]
  have htplus : 0 < t + |x| :=
    add_pos_of_pos_of_nonneg ht (abs_nonneg x)
  have hden : (t + |x|) ^ 2 ≤ (s + |x|) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc
    s / (s + |x|) ^ 2 ≤ (2 * t) / (s + |x|) ^ 2 :=
      div_le_div_of_nonneg_right hst (sq_nonneg _)
    _ ≤ (2 * t) / (t + |x|) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos htplus _) hden
    _ = 2 * (t / (t + |x|) ^ 2) := by ring
end Auto
