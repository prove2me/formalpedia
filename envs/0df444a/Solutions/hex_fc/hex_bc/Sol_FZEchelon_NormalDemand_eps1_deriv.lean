-- Prove2me | solution 1 for FZEchelon.NormalDemand.eps1_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:17:09.711533+00:00
-- url     : https://prove2.me/submissions/07250a7b-5485-4f05-bbf6-eee610456580

-- Gaussian calculus adapted from accepted Prove2Me submission cbfca7b8-f53f-45ec-a715-25ff7080c003.
import Mathlib
import Definitions.hex_d5.hex_30.Def_FZEchelon_NormalDemand_Model

open MeasureTheory ProbabilityTheory in
private lemma fz65_pdf_fun : gaussianPDFReal 0 1
    = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
  funext y
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

open MeasureTheory ProbabilityTheory in
private lemma fz65_pdf_cont : Continuous (gaussianPDFReal 0 1) := by
  rw [fz65_pdf_fun]
  fun_prop

open MeasureTheory ProbabilityTheory in
private lemma fz65_pdf_deriv (y : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-y * gaussianPDFReal 0 1 y) y := by
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-y) y :=
    (((hasDerivAt_pow 2 y).div_const 2).neg).congr_deriv (by norm_num)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [fz65_pdf_fun]
  exact h2.congr_deriv (by ring)

open MeasureTheory ProbabilityTheory in
private lemma fz65_real_eq (s : Set ℝ) :
    (gaussianReal 0 1).real s = ∫ v in s, gaussianPDFReal 0 1 v := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae (ae_of_all _ (fun _ => gaussianPDFReal_nonneg _ _ _)))]

open MeasureTheory ProbabilityTheory in
private lemma fz65_cdf_deriv (y : ℝ) :
    HasDerivAt (fun u => cdf (gaussianReal 0 1) u) (gaussianPDFReal 0 1 y) y := by
  have hI : ∀ u, cdf (gaussianReal 0 1) u = ∫ v in Set.Iic u, gaussianPDFReal 0 1 v := by
    intro u; rw [cdf_eq_real, fz65_real_eq]
  have hint : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have key : (fun u => cdf (gaussianReal 0 1) u)
      = fun u => cdf (gaussianReal 0 1) 0 + ∫ t in (0:ℝ)..u, gaussianPDFReal 0 1 t := by
    funext u
    rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn, hI u, hI 0]
    ring
  rw [key]
  exact ((fz65_pdf_cont.integral_hasStrictDerivAt 0 y).hasDerivAt).const_add
    (cdf (gaussianReal 0 1) 0)

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter Topology
open FZEchelon.NormalDemand FZEchelon.NormalDemand.Data

private lemma rotation_square_identity (s r t A B : ℝ)
    (hs : s ≠ 0) (hr : r ≠ 0) (ht : t ≠ 0)
    (hvar : t ^ 2 = s ^ 2 + r ^ 2) :
    (-(B - A - (s / r) ^ 2 * A) / (s * t / r)) ^ 2 + (B / t) ^ 2 =
      (A / r) ^ 2 + (-(B - A) / s) ^ 2 := by
  have hthree : -(B - A - (s / r) ^ 2 * A) / (s * t / r) =
      (t * (A / r) - r * (B / t)) / s := by
    calc
      _ = ((s ^ 2 + r ^ 2) * (A / r) - r * t * (B / t)) / (s * t) := by
        field_simp [hs, hr, ht] <;> ring
      _ = _ := by
        rw [← hvar]
        field_simp [hs, hr, ht] <;> ring
  have hone : -(B - A) / s = (r * (A / r) - t * (B / t)) / s := by
    field_simp [hs, hr, ht] <;> ring
  rw [hthree, hone]
  have hrot (v z : ℝ) :
      ((t * v - r * z) / s) ^ 2 + z ^ 2 =
        v ^ 2 + ((r * v - t * z) / s) ^ 2 := by
    field_simp [hs]
    linear_combination (v ^ 2 - z ^ 2) * hvar
  exact hrot (A / r) (B / t)

private lemma normal_pdf_product (a b c d : ℝ)
    (hab : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    stdNormalPDF a * stdNormalPDF b = stdNormalPDF c * stdNormalPDF d := by
  change gaussianPDFReal 0 1 a * gaussianPDFReal 0 1 b =
    gaussianPDFReal 0 1 c * gaussianPDFReal 0 1 d
  simp only [fz65_pdf_fun]
  let k : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  change (k * Real.exp (-(a ^ 2 / 2))) * (k * Real.exp (-(b ^ 2 / 2))) =
    (k * Real.exp (-(c ^ 2 / 2))) * (k * Real.exp (-(d ^ 2 / 2)))
  have harg : -(a ^ 2 / 2) + -(b ^ 2 / 2) =
      -(c ^ 2 / 2) + -(d ^ 2 / 2) := by linarith
  calc
    _ = (k * k) * (Real.exp (-(a ^ 2 / 2)) * Real.exp (-(b ^ 2 / 2))) := by ring
    _ = (k * k) * (Real.exp (-(c ^ 2 / 2)) * Real.exp (-(d ^ 2 / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add, harg]
    _ = _ := by ring

theorem solution (D : Data) (hσ : 0 < D.σ) (hhd : 0 < D.hd)
    (hhr : 0 < D.hr) (hpr : 0 < D.pr)
    (hL : 1 ≤ D.L) (hx : ∀ x, D.R D.xstar ≤ D.R x) :
    ∀ x : ℝ, HasDerivAt D.eps1
      (-(D.sd (D.L + D.l + 1)) ^ (-2 : ℤ)
        * ((D.sd (D.l + 1) * stdNormalPDF D.nustar)
            * (stdNormalPDF (D.tau1 x) / D.sd D.L)
          + (x - D.mean (D.L + D.l + 1)) * D.eps1 x)) x := by
  intro x
  have hLpos : (0 : ℝ) < D.L := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hsL : 0 < D.sd D.L := mul_pos (Real.sqrt_pos.2 hLpos) hσ
  have hsl : 0 < D.sd (D.l + 1) := by
    apply mul_pos _ hσ
    apply Real.sqrt_pos.2
    positivity
  have hsT : 0 < D.sd (D.L + D.l + 1) := by
    apply mul_pos _ hσ
    apply Real.sqrt_pos.2
    positivity
  have hmean : D.mean (D.L + D.l + 1) = D.mean D.L + D.mean (D.l + 1) := by
    simp only [Data.mean, Nat.cast_add, Nat.cast_one]
    ring
  have hsd2 (j : ℕ) : (D.sd j) ^ 2 = (j : ℝ) * D.σ ^ 2 := by
    dsimp only [Data.sd]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg j)]
  have hvar : (D.sd (D.L + D.l + 1)) ^ 2 =
      (D.sd D.L) ^ 2 + (D.sd (D.l + 1)) ^ 2 := by
    simp only [hsd2, Nat.cast_add, Nat.cast_one]
    ring
  have hsq : (D.tau3 x) ^ 2 + (D.tau2 x) ^ 2 =
      D.nustar ^ 2 + (D.tau1 x) ^ 2 := by
    have h := rotation_square_identity (D.sd D.L) (D.sd (D.l + 1))
      (D.sd (D.L + D.l + 1)) (D.xstar - D.mean (D.l + 1))
      (x - D.mean (D.L + D.l + 1))
      (ne_of_gt hsL) (ne_of_gt hsl) (ne_of_gt hsT) hvar
    convert h using 1 <;>
      dsimp only [Data.tau3, Data.tau2, Data.tau1, Data.nustar] <;>
      simp only [hmean] <;> ring
  have hpdf := normal_pdf_product (D.tau3 x) (D.tau2 x) D.nustar (D.tau1 x) hsq
  have htau2 : HasDerivAt D.tau2 (1 / D.sd (D.L + D.l + 1)) x := by
    change HasDerivAt (fun y : ℝ => (y - D.mean (D.L + D.l + 1))
      / D.sd (D.L + D.l + 1)) (1 / D.sd (D.L + D.l + 1)) x
    exact ((hasDerivAt_id x).sub_const (D.mean (D.L + D.l + 1))).div_const
      (D.sd (D.L + D.l + 1))
  have htau3 : HasDerivAt D.tau3
      (-1 / (D.sd D.L * D.sd (D.L + D.l + 1) / D.sd (D.l + 1))) x := by
    change HasDerivAt (fun y : ℝ =>
      -(y - (D.xstar + D.mean D.L)
        - (D.sd D.L / D.sd (D.l + 1)) ^ 2 * (D.xstar - D.mean (D.l + 1)))
        / (D.sd D.L * D.sd (D.L + D.l + 1) / D.sd (D.l + 1)))
      (-1 / (D.sd D.L * D.sd (D.L + D.l + 1) / D.sd (D.l + 1))) x
    exact ((((hasDerivAt_id x).sub_const (D.xstar + D.mean D.L)).sub_const
      ((D.sd D.L / D.sd (D.l + 1)) ^ 2 * (D.xstar - D.mean (D.l + 1)))).neg.div_const
        (D.sd D.L * D.sd (D.L + D.l + 1) / D.sd (D.l + 1)))
  have hC : HasDerivAt stdNormalCDF (stdNormalPDF (D.tau3 x)) (D.tau3 x) :=
    fz65_cdf_deriv (D.tau3 x)
  have hP : HasDerivAt stdNormalPDF (-D.tau2 x * stdNormalPDF (D.tau2 x))
      (D.tau2 x) := fz65_pdf_deriv (D.tau2 x)
  have he := ((hC.comp x htau3).mul (hP.comp x htau2)).div_const
    (D.sd (D.L + D.l + 1))
  apply he.congr_deriv
  calc
    _ = -(D.sd (D.l + 1) * (stdNormalPDF (D.tau3 x) * stdNormalPDF (D.tau2 x))
          + D.sd D.L * (x - D.mean (D.L + D.l + 1)) * D.eps1 x)
        / (D.sd D.L * (D.sd (D.L + D.l + 1)) ^ 2) := by
      simp only [Function.comp_apply, Data.eps1, Data.tau2]
      field_simp [ne_of_gt hsL, ne_of_gt hsl, ne_of_gt hsT] <;> ring
    _ = -(D.sd (D.l + 1) * (stdNormalPDF D.nustar * stdNormalPDF (D.tau1 x))
          + D.sd D.L * (x - D.mean (D.L + D.l + 1)) * D.eps1 x)
        / (D.sd D.L * (D.sd (D.L + D.l + 1)) ^ 2) := by rw [hpdf]
    _ = _ := by
      simp only [zpow_neg, zpow_ofNat]
      field_simp [ne_of_gt hsL, ne_of_gt hsT] <;> ring

