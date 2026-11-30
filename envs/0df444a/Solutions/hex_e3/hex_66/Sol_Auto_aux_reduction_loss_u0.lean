-- Prove2me | solution 1 for Auto.aux_reduction_loss_u0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:43:17.064629+00:00
-- url     : https://prove2.me/submissions/096dbed4-ba74-463e-9cdf-ae7bbde46402

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_f4.hex_41.Thm_Auto_aux_reduction_min_scale_third_le
public import Theorems.hex_21.hex_56.Thm_Auto_aux_reduction_one_third_times_bump_eq
public import Theorems.hex_23.hex_ca.Thm_Auto_aux_reduction_min_split
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {t0 t1 lam : ℝ} {h : ℕ}
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hscale0 : t0 / lam ≤ Real.rpow 2 (-(h : ℝ)))
    (hscale1 : t1 / lam ≤ Real.rpow 2 (-(h : ℝ)))
    (p w1 : ℝ) :
    min 1 (lam⁻¹ * |p|) *
        scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) ≤
      2 * Real.rpow 2 (-((h : ℝ) / 3)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
  let r : ℝ := Real.rpow 2 (-((h : ℝ) / 3))
  let z0 : ℝ := Real.rpow (1 + t0⁻¹ * |w1 + p|) (1 / 3 : ℝ)
  let z1 : ℝ := Real.rpow (1 + t1⁻¹ * |w1 - p|) (1 / 3 : ℝ)
  have hlam2 : 0 < 2 * lam := by positivity
  have hscale0half : t0 / (2 * lam) ≤ Real.rpow 2 (-(h : ℝ)) := by
    calc
      t0 / (2 * lam) = (1 / 2 : ℝ) * (t0 / lam) := by
        field_simp [ne_of_gt hlam]
      _ ≤ t0 / lam := by
        have hnon : 0 ≤ t0 / lam := div_nonneg ht0.le hlam.le
        nlinarith
      _ ≤ Real.rpow 2 (-(h : ℝ)) := hscale0
  have hscale1half : t1 / (2 * lam) ≤ Real.rpow 2 (-(h : ℝ)) := by
    calc
      t1 / (2 * lam) = (1 / 2 : ℝ) * (t1 / lam) := by
        field_simp [ne_of_gt hlam]
      _ ≤ t1 / lam := by
        have hnon : 0 ≤ t1 / lam := div_nonneg ht1.le hlam.le
        nlinarith
      _ ≤ Real.rpow 2 (-(h : ℝ)) := hscale1
  have hsplit := aux_reduction_min_split lam p w1 hlam
  have hmin0 := aux_reduction_min_scale_third_le ht0 hlam2 hscale0half (-w1 - p)
  have hmin1 := aux_reduction_min_scale_third_le ht1 hlam2 hscale1half (w1 - p)
  have hmin0' : min 1 ((2 * lam)⁻¹ * |-w1 - p|) ≤ r * z0 := by
    rw [show -w1 - p = -(w1 + p) by ring, abs_neg]
    change min 1 ((2 * lam)⁻¹ * |w1 + p|) ≤
      Real.rpow 2 (-((h : ℝ) / 3)) *
        Real.rpow (1 + t0⁻¹ * |w1 + p|) (1 / 3 : ℝ)
    rw [show -w1 - p = -(w1 + p) by ring, abs_neg] at hmin0
    exact hmin0
  have hmin1' : min 1 ((2 * lam)⁻¹ * |w1 - p|) ≤ r * z1 := by
    exact hmin1
  have hmin : min 1 (lam⁻¹ * |p|) ≤ r * z0 + r * z1 := by
    exact hsplit.trans (add_le_add hmin0' hmin1')
  have hB0 : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht0
  have hB1 : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht1
  have hprod : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := mul_nonneg hB0 hB1
  have hfirst := mul_le_mul_of_nonneg_right hmin hprod
  have hred0 : scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) ≤
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) :=
    aux_scaledBracketBumpReal_exponent_reduce (7 / 6 : ℝ) (3 / 2 : ℝ) t0 (w1 + p)
      ht0 (by norm_num)
  have hred1 : scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) ≤
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) :=
    aux_scaledBracketBumpReal_exponent_reduce (7 / 6 : ℝ) (3 / 2 : ℝ) t1 (w1 - p)
      ht1 (by norm_num)
  have hreal0 := aux_reduction_one_third_times_bump_eq t0 (w1 + p) ht0
  have hreal1 := aux_reduction_one_third_times_bump_eq t1 (w1 - p) ht1
  have hr : 0 ≤ r := by
    dsimp [r]
    positivity
  have hR0 : r * z0 * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) ≤
        r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
    calc
      r * z0 * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) =
          r * (z0 * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p)) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by ring
      _ = r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
          change r *
              (Real.rpow (1 + t0⁻¹ * |w1 + p|) (1 / 3 : ℝ) *
                scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p)) *
                scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) = _
          exact congrArg (fun q : ℝ => r * q *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) hreal0
      _ ≤ r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
          exact mul_le_mul_of_nonneg_left hred1
            (mul_nonneg hr (aux_scaledBracketBumpReal_nonneg _ _ _ ht0))
  have hR1 : r * z1 * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) ≤
        r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
    calc
      r * z1 * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) =
          r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
            (z1 * scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) := by ring
      _ = r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
          change r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
              (Real.rpow (1 + t1⁻¹ * |w1 - p|) (1 / 3 : ℝ) *
                scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) = _
          exact congrArg (fun q : ℝ => r *
            scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) * q) hreal1
      _ ≤ r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
          calc
            r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
                scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) =
                (r * scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) *
                  scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) := by ring
            _ ≤ (r * scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) *
                  scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) :=
              mul_le_mul_of_nonneg_left hred0
                (mul_nonneg hr (aux_scaledBracketBumpReal_nonneg _ _ _ ht1))
            _ = r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
                  scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by ring
  calc
    min 1 (lam⁻¹ * |p|) * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) ≤
        (r * z0 + r * z1) *
          (scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) := by
      simpa only [mul_assoc] using hfirst
    _ = r * z0 * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) +
        r * z1 * scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by ring
    _ ≤ r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) +
        r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) :=
      add_le_add hR0 hR1
    _ = 2 * Real.rpow 2 (-((h : ℝ) / 3)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
      dsimp [r]
      ring
end Auto
