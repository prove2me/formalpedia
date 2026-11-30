-- Prove2me | solution 1 for PeskirShiryaev.UltimateMaximum.gaussian_max_square_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:59:13.106983+00:00
-- url     : https://prove2.me/submissions/9f1e92f9-9917-4435-b8c5-8d39118b8f80

import Mathlib
import Definitions.hex_e8.hex_09.Def_PeskirShiryaev_UltimateMaximum_predictionModel
import Theorems.hex_2a.hex_a7.Thm_PeskirShiryaev_UltimateMaximum_candidate_equations

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace GMSB
open PeskirShiryaev.UltimateMaximum

lemma phi_eq : phi = fun x => Real.exp (-(1 / 2 : ℝ) * x ^ 2) / Real.sqrt (2 * Real.pi) := by
  funext x; unfold phi; congr 2; ring

lemma phi_cont : Continuous phi := by
  rw [phi_eq]; fun_prop

lemma phi_pos (x : ℝ) : 0 < phi x := by
  unfold phi; positivity

lemma phi_int : Integrable phi := by
  rw [phi_eq]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).div_const _

lemma phi_total : ∫ x, phi x = 1 := by
  rw [phi_eq]
  simp only
  rw [integral_div, integral_gaussian]
  have : Real.pi / (1 / 2) = 2 * Real.pi := by ring
  rw [this, div_self]
  positivity

lemma phi_even (x : ℝ) : phi (-x) = phi x := by
  unfold phi; rw [neg_sq]

lemma Phi0 : Phi 0 = 1 / 2 := by
  have h1 : (∫ x in Iic (0 : ℝ), phi x) = ∫ x in Ioi (0 : ℝ), phi x := by
    have := integral_comp_neg_Iic (0 : ℝ) phi
    simp only [neg_zero, phi_even] at this
    exact this
  have h2 := intervalIntegral.integral_Iic_add_Ioi (f := phi) (b := 0) (μ := volume)
    phi_int.integrableOn phi_int.integrableOn
  rw [phi_total, ← h1] at h2
  unfold Phi; linarith

lemma Phi_eq (y : ℝ) : Phi y = Phi 0 + ∫ x in (0 : ℝ)..y, phi x := by
  unfold Phi
  rw [← intervalIntegral.integral_Iic_sub_Iic phi_int.integrableOn
    phi_int.integrableOn]
  ring

lemma Phi_deriv (y : ℝ) : HasDerivAt Phi (phi y) y := by
  have : Phi = fun y => Phi 0 + ∫ x in (0 : ℝ)..y, phi x := funext Phi_eq
  rw [this]
  exact ((phi_cont.integral_hasStrictDerivAt 0 y).hasDerivAt).const_add _

lemma Phi_cont : Continuous Phi :=
  continuous_iff_continuousAt.mpr fun y => (Phi_deriv y).continuousAt

lemma phi_deriv (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x :=
    (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by push_cast; ring)
  have h2 := h1.exp.div_const (Real.sqrt (2 * Real.pi))
  unfold phi
  exact h2.congr_deriv (by ring)

lemma Phi_mono : Monotone Phi :=
  (strictMono_of_hasDerivAt_pos Phi_deriv phi_pos).monotone

lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := by
  rw [← phi_total]; unfold Phi
  exact setIntegral_le_integral phi_int (ae_of_all _ fun y => (phi_pos y).le)

lemma Phi_neg (z : ℝ) : Phi (-z) = 1 - Phi z := by
  have hd : ∀ x, HasDerivAt (fun z => Phi z + Phi (-z)) 0 x := by
    intro x
    have h : HasDerivAt (fun z => Phi z + Phi (-z)) (phi x + phi (-x) * -1) x :=
      (Phi_deriv x).add ((Phi_deriv (-x)).comp x (hasDerivAt_neg x))
    exact h.congr_deriv (by rw [phi_even]; ring)
  have hc := is_const_of_deriv_eq_zero (f := fun z => Phi z + Phi (-z))
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) z 0
  simp only [neg_zero, Phi0] at hc
  linarith

lemma pdf_eq (x : ℝ) : gaussianPDFReal 0 1 x = phi x := by
  rw [gaussianPDFReal]; unfold phi
  simp only [NNReal.coe_one, mul_one, sub_zero]
  ring

lemma int_gauss (f : ℝ → ℝ) : ∫ x, f x ∂(gaussianReal 0 1) = ∫ x, phi x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [pdf_eq, smul_eq_mul]

lemma k_formula (z : ℝ) (hz : 0 ≤ z) :
    ∫ x, max (z ^ 2 - x ^ 2) 0 ∂(gaussianReal 0 1) =
      (z ^ 2 - 1) * (2 * Phi z - 1) + 2 * z * phi z := by
  rw [int_gauss]
  have e1 : ∫ x, phi x * max (z ^ 2 - x ^ 2) 0 = ∫ x in Icc (-z) z, phi x * (z ^ 2 - x ^ 2) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-z) z)]
    · refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
      rw [max_eq_left]
      have := abs_le.2 ⟨hx.1, hx.2⟩
      nlinarith [sq_abs x, abs_nonneg x]
    · intro x hx
      have : z < |x| := by
        by_contra h; push Not at h
        exact hx ⟨(abs_le.1 h).1, (abs_le.1 h).2⟩
      rw [max_eq_right, mul_zero]
      nlinarith [sq_abs x, abs_nonneg x]
  rw [e1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (z ^ 2 - 1) * Phi x + x * phi x)]
  · simp only [phi_even, Phi_neg]; ring
  · intro x _
    have h : HasDerivAt (fun x => (z ^ 2 - 1) * Phi x + x * phi x)
        ((z ^ 2 - 1) * phi x + (1 * phi x + x * (-x * phi x))) x :=
      ((Phi_deriv x).const_mul (z ^ 2 - 1)).add ((hasDerivAt_id' x).mul (phi_deriv x))
    exact h.congr_deriv (by ring)
  · exact (phi_cont.mul (by fun_prop)).intervalIntegrable _ _

lemma integrable_sq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).integrable_sq

lemma integral_sq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id
    integral_id_gaussianReal
  rw [variance_id_gaussianReal] at h
  simpa using h.symm

lemma decomp (u d x : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    max d (Real.sqrt u * |x|) ^ 2 = u * x ^ 2 + max (d ^ 2 - u * x ^ 2) 0 := by
  have ha : 0 ≤ Real.sqrt u * |x| := by positivity
  have ha2 : (Real.sqrt u * |x|) ^ 2 = u * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu, sq_abs]
  rcases le_total d (Real.sqrt u * |x|) with h | h
  · rw [max_eq_right h, max_eq_right, ha2]; · ring
    nlinarith
  · rw [max_eq_left h, max_eq_left]; · ring
    nlinarith

lemma integrable_trunc (u d : ℝ) (hu : 0 ≤ u) :
    Integrable (fun x : ℝ => max (d ^ 2 - u * x ^ 2) 0) (gaussianReal 0 1) := by
  refine (integrable_const (d ^ 2)).mono'
    (by fun_prop : Continuous fun x : ℝ => max (d ^ 2 - u * x ^ 2) 0).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by nlinarith [sq_nonneg x]) (sq_nonneg d)

lemma G_eq (u d : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    Integrable (fun x => max d (Real.sqrt u * |x|) ^ 2) (gaussianReal 0 1) ∧
    ∫ x, max d (Real.sqrt u * |x|) ^ 2 ∂(gaussianReal 0 1) =
      u + ∫ x, max (d ^ 2 - u * x ^ 2) 0 ∂(gaussianReal 0 1) := by
  have e : (fun x => max d (Real.sqrt u * |x|) ^ 2) =
      fun x => u * x ^ 2 + max (d ^ 2 - u * x ^ 2) 0 := funext fun x => decomp u d x hu hd
  have hi1 : Integrable (fun x : ℝ => u * x ^ 2) (gaussianReal 0 1) := integrable_sq.const_mul u
  rw [e]
  refine ⟨hi1.add (integrable_trunc u d hu), ?_⟩
  rw [integral_add hi1 (integrable_trunc u d hu), integral_const_mul, integral_sq, mul_one]

lemma K_eq (u d : ℝ) (hu : 0 < u) (hd : 0 ≤ d) :
    ∫ x, max (d ^ 2 - u * x ^ 2) 0 ∂(gaussianReal 0 1) =
      u * ((((d / Real.sqrt u) ^ 2 - 1) * (2 * Phi (d / Real.sqrt u) - 1) +
        2 * (d / Real.sqrt u) * phi (d / Real.sqrt u))) := by
  have e : (fun x : ℝ => max (d ^ 2 - u * x ^ 2) 0) =
      fun x => u * max ((d / Real.sqrt u) ^ 2 - x ^ 2) 0 := by
    funext x
    rw [mul_max_of_nonneg _ _ hu.le, mul_zero, div_pow, Real.sq_sqrt hu.le]
    congr 1
    field_simp
  rw [e, integral_const_mul, k_formula _ (div_nonneg hd (Real.sqrt_nonneg _))]

noncomputable def mf (z : ℝ) : ℝ :=
  (z ^ 2 - 1) * (2 * Phi z - 1) + 2 * z * phi z
    - (2 * Phi criticalLevel - 1) * z ^ 2 + 1 - (2 * Phi criticalLevel - 1)

lemma mf_deriv (z : ℝ) : HasDerivAt mf (4 * z * (Phi z - Phi criticalLevel)) z := by
  have h : HasDerivAt mf
      ((2 * z) * (2 * Phi z - 1) + (z ^ 2 - 1) * (2 * phi z) +
        (2 * phi z + 2 * z * (-z * phi z)) - (2 * Phi criticalLevel - 1) * (2 * z)) z := by
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2 - 1) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).sub_const 1
    have h2 : HasDerivAt (fun z => 2 * Phi z - 1) (2 * phi z) z :=
      ((Phi_deriv z).const_mul 2).sub_const 1
    have h3 : HasDerivAt (fun z => 2 * z * phi z) (2 * phi z + 2 * z * (-z * phi z)) z := by
      have := ((hasDerivAt_id' z).const_mul 2).mul (phi_deriv z)
      exact this.congr_deriv (by ring)
    have h4 : HasDerivAt (fun z : ℝ => (2 * Phi criticalLevel - 1) * z ^ 2)
        ((2 * Phi criticalLevel - 1) * (2 * z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_mul (2 * Phi criticalLevel - 1)
    exact ((((h1.mul h2).add h3).sub h4).add_const 1).sub_const _
  exact h.congr_deriv (by ring)

lemma crit_pos : 0 < criticalLevel := candidate_equations.1
lemma crit_root : rootEquation criticalLevel = 0 := candidate_equations.2.1

lemma mf_crit : mf criticalLevel = 0 := by
  have h := crit_root
  unfold rootEquation at h
  unfold mf
  linear_combination -h

lemma mf_cont : Continuous mf :=
  continuous_iff_continuousAt.mpr fun y => (mf_deriv y).continuousAt

lemma mf_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ mf z := by
  rcases le_total z criticalLevel with h | h
  · have hA : AntitoneOn mf (Icc 0 criticalLevel) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) mf_cont.continuousOn
      · exact fun x _ => (mf_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(mf_deriv x).deriv]
        have := Phi_mono hx.2.le
        nlinarith [hx.1]
    have := hA ⟨hz, h⟩ ⟨crit_pos.le, le_rfl⟩ h
    rw [mf_crit] at this; exact this
  · have hM : MonotoneOn mf (Ici criticalLevel) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) mf_cont.continuousOn
      · exact fun x _ => (mf_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(mf_deriv x).deriv]
        have := Phi_mono (le_of_lt hx)
        have hx0 : 0 < x := lt_trans crit_pos hx
        nlinarith
    have := hM (le_refl criticalLevel) (show criticalLevel ≤ z from h) h
    rw [mf_crit] at this; exact this

lemma sqmax_le (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg a]
  · rw [max_eq_left h]; nlinarith [sq_nonneg b]

lemma G_cont :
    Continuous (fun p : ℝ × ℝ => ∫ x, max p.2 (Real.sqrt p.1 * |x|) ^ 2 ∂(gaussianReal 0 1)) := by
  rw [continuous_iff_continuousAt]
  intro p0
  set R := |p0.1| + 1
  set D := |p0.2| + 1
  have hR : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, |p.1| < R :=
    Filter.Tendsto.eventually_lt_const (by simp [R]) ((continuous_abs.comp continuous_fst).tendsto p0)
  have hD : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, |p.2| < D :=
    Filter.Tendsto.eventually_lt_const (by simp [D]) ((continuous_abs.comp continuous_snd).tendsto p0)
  refine continuousAt_of_dominated (bound := fun x => D ^ 2 + R * x ^ 2) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p =>
      (by fun_prop : Continuous fun x : ℝ => max p.2 (Real.sqrt p.1 * |x|) ^ 2).aestronglyMeasurable
  · filter_upwards [hR, hD] with p hp1 hp2
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine (sqmax_le _ _).trans ?_
    have h1 : p.2 ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs p.2]; exact pow_le_pow_left₀ (abs_nonneg _) hp2.le 2
    have h2 : (Real.sqrt p.1 * |x|) ^ 2 ≤ R * x ^ 2 := by
      rw [mul_pow, sq_abs]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
      have hR0 : 0 ≤ R := by positivity
      have : Real.sqrt p.1 ≤ Real.sqrt R :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans hp1.le)
      calc Real.sqrt p.1 ^ 2 ≤ Real.sqrt R ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
        _ = R := Real.sq_sqrt hR0
    linarith
  · exact (integrable_const _).add (integrable_sq.const_mul R)
  · exact ae_of_all _ fun x => (by fun_prop : Continuous fun p : ℝ × ℝ =>
      max p.2 (Real.sqrt p.1 * |x|) ^ 2).continuousAt

end GMSB

open PeskirShiryaev.UltimateMaximum GMSB in
theorem solution :
    (∀ u d : ℝ, 0 ≤ u → 0 ≤ d →
      Integrable (fun x => max d (Real.sqrt u * |x|) ^ 2) (gaussianReal 0 1) ∧
      ∫ x, max d (Real.sqrt u * |x|) ^ 2 ∂(gaussianReal 0 1) ≤ d ^ 2 + u) ∧
    Continuous (fun p : ℝ × ℝ => ∫ x, max p.2 (Real.sqrt p.1 * |x|) ^ 2 ∂(gaussianReal 0 1)) ∧
    (∀ u d : ℝ, 0 ≤ u → 0 ≤ d →
      (2 * Phi criticalLevel - 1) * (u + d ^ 2) ≤
        ∫ x, max d (Real.sqrt u * |x|) ^ 2 ∂(gaussianReal 0 1)) ∧
    (∀ u : ℝ, 0 ≤ u →
      ∫ x, max (criticalLevel * Real.sqrt u) (Real.sqrt u * |x|) ^ 2 ∂(gaussianReal 0 1) =
        (2 * Phi criticalLevel - 1) * (u + (criticalLevel * Real.sqrt u) ^ 2)) := by
  refine ⟨fun u d hu hd => ?_, G_cont, fun u d hu hd => ?_, fun u hu => ?_⟩
  · obtain ⟨hi, he⟩ := G_eq u d hu hd
    refine ⟨hi, ?_⟩
    rw [he]
    have : ∫ x, max (d ^ 2 - u * x ^ 2) 0 ∂(gaussianReal 0 1) ≤ d ^ 2 := by
      have h := integral_mono (integrable_trunc u d hu) (integrable_const (d ^ 2))
        (fun x => max_le (by nlinarith [sq_nonneg x]) (sq_nonneg d))
      simpa using h
    linarith
  · obtain ⟨_, he⟩ := G_eq u d hu hd
    rw [he]
    rcases hu.eq_or_lt with rfl | hu'
    · simp only [zero_mul, sub_zero, max_eq_left (sq_nonneg d)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, zero_add]
      nlinarith [Phi_le_one criticalLevel, sq_nonneg d]
    · rw [K_eq u d hu' hd]
      set z := d / Real.sqrt u
      have hz : 0 ≤ z := div_nonneg hd (Real.sqrt_nonneg _)
      have hd2 : d ^ 2 = u * z ^ 2 := by
        simp only [z]; rw [div_pow, Real.sq_sqrt hu]; field_simp
      have hm := mul_nonneg hu'.le (mf_nonneg z hz)
      unfold mf at hm
      rw [hd2]; nlinarith
  · rcases hu.eq_or_lt with rfl | hu'
    · simp
    · obtain ⟨_, he⟩ := G_eq u (criticalLevel * Real.sqrt u) hu
        (mul_nonneg crit_pos.le (Real.sqrt_nonneg _))
      rw [he, K_eq u _ hu' (mul_nonneg crit_pos.le (Real.sqrt_nonneg _))]
      have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu').ne'
      rw [mul_div_assoc, div_self hs, mul_one]
      have hm := mf_crit
      unfold mf at hm
      rw [mul_pow, Real.sq_sqrt hu]
      linear_combination u * hm
