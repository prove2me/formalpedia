-- Prove2me | solution 1 for LeJEPA.ecfDistance_stability
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T22:23:45.626848+00:00
-- url     : https://prove2.me/submissions/d95a843b-8c07-4bf2-bc76-d716ff89fbc8

import Mathlib
import Definitions.hex_48.hex_7c.Def_LeJEPA_Basic

open MeasureTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

open LeJEPA

namespace LeJEPAAux

open Complex

theorem norm_cexp_neg (t y : ℝ) : ‖cexp (-(I * (t : ℂ) * (y : ℂ)))‖ = 1 := by
  have : -(I * (t : ℂ) * (y : ℂ)) = ((-(t * y) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Differentiation under the integral sign for an oscillatory integral. -/
theorem hasDerivAt_osc (H : ℝ → ℂ) (hHm : AEStronglyMeasurable H volume) (h0 : Integrable H)
    (h1 : Integrable fun t : ℝ => (t : ℂ) * H t) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ t : ℝ, H t * cexp (-(I * (t : ℂ) * (y : ℂ))))
      (∫ t : ℝ, (-(I * (t : ℂ))) * H t * cexp (-(I * (t : ℂ) * (y : ℂ)))) y := by
  have hcm : ∀ y : ℝ, AEStronglyMeasurable (fun t : ℝ => cexp (-(I * (t : ℂ) * (y : ℂ)))) volume :=
    fun y => (by fun_prop : Continuous fun t : ℝ => cexp (-(I * (t : ℂ) * (y : ℂ)))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := Set.univ)
    (F := fun (y : ℝ) (t : ℝ) => H t * cexp (-(I * (t : ℂ) * (y : ℂ))))
    (F' := fun (y : ℝ) (t : ℝ) => (-(I * (t : ℂ))) * H t * cexp (-(I * (t : ℂ) * (y : ℂ))))
    (bound := fun (t : ℝ) => ‖(t : ℂ) * H t‖) Filter.univ_mem
    (Eventually.of_forall fun (y : ℝ) => hHm.mul (hcm y)) ?_ ?_ ?_ h1.norm ?_).2
  · refine h0.norm.mono' (hHm.mul (hcm y)) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_cexp_neg, mul_one]
  · exact (((by fun_prop : Continuous fun t : ℝ => -(I * (t : ℂ))).aestronglyMeasurable).mul hHm).mul (hcm y)
  · refine Eventually.of_forall fun (t : ℝ) (x : ℝ) _ => ?_
    rw [norm_mul, norm_mul, norm_cexp_neg, mul_one, norm_neg, norm_mul, Complex.norm_I, one_mul,
      norm_mul]
  · refine Eventually.of_forall fun (t : ℝ) (x : ℝ) _ => ?_
    have h := ((hasDerivAt_id (x : ℂ)).const_mul (-(I * (t : ℂ)))).cexp
    have h' := (h.comp_ofReal).const_mul (H t)
    have hfe : (fun y : ℝ => H t * cexp (-(I * (t : ℂ) * (y : ℂ)))) =
        fun y : ℝ => H t * cexp (-(I * (t : ℂ)) * id (y : ℂ)) := by
      funext y
      simp only [id]
      congr 2
      ring
    rw [hfe]
    refine h'.congr_deriv ?_
    simp only [id, mul_one]
    rw [show -(I * (t : ℂ) * (x : ℂ)) = -(I * (t : ℂ)) * (x : ℂ) by ring]
    ring

theorem int_abs_pow (s : ℝ) (hs : 0 < s) (k : ℕ) :
    Integrable fun t : ℝ => |t| ^ k * Real.exp (-(s ^ 2 * t ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := s ^ 2) (by positivity) (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  refine h.norm.congr (Eventually.of_forall fun t => ?_)
  simp only [Real.rpow_natCast, norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos (Real.exp_pos _),
    neg_mul]

theorem J1 (s : ℝ) (hs : 0 < s) : ∫ t : ℝ, |t| * Real.exp (-(s ^ 2 * t ^ 2)) = 1 / s ^ 2 := by
  have h := integral_comp_abs (f := fun x : ℝ => x * Real.exp (-(s ^ 2 * x ^ 2)))
  simp only [sq_abs] at h
  rw [h]
  have h2 := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := s ^ 2) (by norm_num)
    (by norm_num) (by positivity)
  have h3 : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(s ^ 2 * x ^ 2)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-s ^ 2 * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp [neg_mul]
  rw [h3, h2]
  have e1 : (-(1 + 1) / 2 : ℝ) = -1 := by norm_num
  have e2 : ((1 + 1) / 2 : ℝ) = 1 := by norm_num
  rw [e1, e2, Real.Gamma_one, Real.rpow_neg_one]
  field_simp

theorem J2 (s : ℝ) (hs : 0 < s) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-(s ^ 2 * t ^ 2)) = Real.sqrt Real.pi / (2 * s ^ 3) := by
  have h := integral_comp_abs (f := fun x : ℝ => x ^ 2 * Real.exp (-(s ^ 2 * x ^ 2)))
  simp only [sq_abs] at h
  rw [h]
  have h2 := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := s ^ 2) (by norm_num)
    (by norm_num) (by positivity)
  have h3 : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(s ^ 2 * x ^ 2)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-s ^ 2 * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp [neg_mul]
  rw [h3, h2]
  have e1 : (-(2 + 1) / 2 : ℝ) = -(3 / 2) := by norm_num
  have e2 : ((2 + 1) / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  have e3 : (s ^ 2) ^ (-(3 / 2) : ℝ) = (s ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
      ← Real.rpow_natCast s 3]
    norm_num
  rw [e1, e2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, e3]
  field_simp

theorem core (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 < s) (z : Fin N → ℝ) (i : Fin N) :
    ∃ D1 D2 : ℝ → ℝ,
      (∀ y, HasDerivAt (fun y => ecfDistance s (Function.update z i y)) (D1 y) y) ∧
      (∀ y, HasDerivAt D1 (D2 y) y) ∧ Continuous D2 ∧
      (∀ y, |D1 y| ≤ 4 / (N * s ^ 2)) ∧
      (∀ y, |D2 y| ≤ 4 / N * (Real.sqrt Real.pi / (2 * s ^ 3))) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  let w : ℝ → ℝ := fun t => Real.exp (-(s ^ 2 * t ^ 2))
  have hw_cont : Continuous w := by simp only [w]; fun_prop
  let cc : ℝ → ℂ := fun t =>
    (1 / (N : ℂ)) * ∑ j ∈ Finset.univ.erase i, cexp (I * (t : ℂ) * (z j : ℂ)) - stdGaussCF t
  have hcc_cont : Continuous cc := by simp only [cc, stdGaussCF]; fun_prop
  have hcc : ∀ t, ‖cc t‖ ≤ 2 := by
    intro t
    have h1 : ‖(1 / (N : ℂ)) * ∑ j ∈ Finset.univ.erase i, cexp (I * (t : ℂ) * (z j : ℂ))‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, div_mul_eq_mul_div, one_mul,
        div_le_one hNpos]
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ j ∈ Finset.univ.erase i, ‖cexp (I * (t : ℂ) * (z j : ℂ))‖ ≤ 1 := by
        intro j _
        have : I * (t : ℂ) * (z j : ℂ) = ((t * z j : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      refine (Finset.sum_le_card_nsmul _ _ 1 hb).trans ?_
      simp only [nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.erase i).card ≤ N := by
        simpa using Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
      exact_mod_cast hcard
    have h2 : ‖stdGaussCF t‖ ≤ 1 := by
      simp only [stdGaussCF, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by have := sq_nonneg t; linarith)
    exact (norm_sub_le _ _).trans (by linarith)
  let H : ℕ → ℝ → ℂ := fun k t => (-(I * (t : ℂ))) ^ k * ((w t : ℂ) * cc t)
  have hH_cont : ∀ k, Continuous (H k) := fun k =>
    ((by fun_prop : Continuous fun t : ℝ => -(I * (t : ℂ))).pow k).mul
      ((Complex.continuous_ofReal.comp hw_cont).mul hcc_cont)
  have hH_norm : ∀ (k : ℕ) (t : ℝ), ‖H k t‖ ≤ 2 * (|t| ^ k * w t) := by
    intro k t
    simp only [H]
    rw [norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h := hcc t
    have hw : 0 ≤ |t| ^ k * w t := mul_nonneg (by positivity) (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left h hw]
  have hH_int : ∀ k, Integrable (H k) := fun k =>
    ((int_abs_pow s hs k).const_mul 2).mono' (hH_cont k).aestronglyMeasurable
      (Eventually.of_forall (hH_norm k))
  have hH_succ : ∀ (k : ℕ) (t : ℝ), (-(I * (t : ℂ))) * H k t = H (k + 1) t := by
    intro k t; simp only [H]; ring
  let G : ℕ → ℝ → ℂ := fun k y => ∫ t : ℝ, H k t * cexp (-(I * (t : ℂ) * (y : ℂ)))
  have hHE_int : ∀ (k : ℕ) (y : ℝ), Integrable fun t : ℝ => H k t * cexp (-(I * (t : ℂ) * (y : ℂ))) := by
    intro k y
    refine (hH_int k).norm.mono' ((hH_cont k).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_cexp_neg, mul_one]
  have hG : ∀ (k : ℕ) (y : ℝ), HasDerivAt (G k) (G (k + 1) y) y := by
    intro k y
    have h1 : Integrable fun t : ℝ => (t : ℂ) * H k t := by
      refine ((hH_int (k + 1)).const_mul I).congr (Eventually.of_forall fun t => ?_)
      simp only
      rw [← hH_succ k t]
      linear_combination (-(t : ℂ) * H k t) * Complex.I_mul_I
    have h := hasDerivAt_osc (H k) (hH_cont k).aestronglyMeasurable (hH_int k) h1 y
    simp only [hH_succ] at h
    exact h
  have hGnorm : ∀ (k : ℕ) (y : ℝ), ‖G k y‖ ≤ 2 * ∫ t : ℝ, |t| ^ k * w t := by
    intro k y
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hHE_int k y).norm ((int_abs_pow s hs k).const_mul 2) fun t => ?_
    simp only
    rw [norm_mul, norm_cexp_neg, mul_one]
    exact hH_norm k t
  have hsplit : ∀ y t : ℝ, ‖empCF (Function.update z i y) t - stdGaussCF t‖ ^ 2 =
      ‖cc t‖ ^ 2 + 1 / (N : ℝ) ^ 2 + 2 / N * (cc t * cexp (-(I * (t : ℂ) * (y : ℂ)))).re := by
    intro y t
    have hE : empCF (Function.update z i y) t - stdGaussCF t =
        cc t + (1 / (N : ℂ)) * cexp (I * (t : ℂ) * (y : ℂ)) := by
      simp only [empCF, cc]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have : ∑ j ∈ Finset.univ.erase i, cexp (I * (t : ℂ) * ((Function.update z i y j : ℝ) : ℂ)) =
          ∑ j ∈ Finset.univ.erase i, cexp (I * (t : ℂ) * (z j : ℂ)) :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this]
      ring
    have hconj : (starRingEnd ℂ) ((1 / (N : ℂ)) * cexp (I * (t : ℂ) * (y : ℂ))) =
        (1 / (N : ℂ)) * cexp (-(I * (t : ℂ) * (y : ℂ))) := by
      rw [map_mul, ← Complex.exp_conj]
      simp
    have hnE : ‖cexp (I * (t : ℂ) * (y : ℂ))‖ = 1 := by
      have : I * (t : ℂ) * (y : ℂ) = ((t * y : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hns : Complex.normSq ((1 / (N : ℂ)) * cexp (I * (t : ℂ) * (y : ℂ))) = 1 / (N : ℝ) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, norm_div, norm_one, Complex.norm_natCast, hnE]
      ring
    rw [hE, Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, hconj, hns]
    have : cc t * (1 / (N : ℂ) * cexp (-(I * (t : ℂ) * (y : ℂ)))) =
        ((1 / (N : ℝ) : ℝ) : ℂ) * (cc t * cexp (-(I * (t : ℂ) * (y : ℂ)))) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
    ring
  let K : ℝ := ∫ t, w t * (‖cc t‖ ^ 2 + 1 / (N : ℝ) ^ 2)
  have hA : Integrable fun t => w t * (‖cc t‖ ^ 2 + 1 / (N : ℝ) ^ 2) := by
    refine Integrable.mono' ((int_abs_pow s hs 0).const_mul (4 + 1 / (N : ℝ) ^ 2))
      (hw_cont.mul ((hcc_cont.norm.pow 2).add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have h := hcc t
    have h0 := norm_nonneg (cc t)
    have hw0 : 0 < w t := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [pow_zero, one_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hw0.le
  have hf : ∀ y, ecfDistance s (Function.update z i y) = K + 2 / N * (G 0 y).re := by
    intro y
    have hBre : Integrable fun t : ℝ => (H 0 t * cexp (-(I * (t : ℂ) * (y : ℂ)))).re :=
      Complex.reCLM.integrable_comp (hHE_int 0 y)
    have hre : (G 0 y).re = ∫ t : ℝ, (H 0 t * cexp (-(I * (t : ℂ) * (y : ℂ)))).re :=
      (Complex.reCLM.integral_comp_comm (hHE_int 0 y)).symm
    simp only [ecfDistance]
    rw [hre, ← integral_const_mul, ← integral_add hA (hBre.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hsplit, H, pow_zero, one_mul]
    rw [mul_assoc ((w t : ℝ) : ℂ), Complex.re_ofReal_mul]
    simp only [w]
    ring
  have hre_deriv : ∀ k y, HasDerivAt (fun y => (G k y).re) (G (k + 1) y).re y := fun k y =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hG k y)
  refine ⟨fun y => 2 / N * (G 1 y).re, fun y => 2 / N * (G 2 y).re, fun y => ?_,
    fun y => (hre_deriv 1 y).const_mul _, ?_, fun y => ?_, fun y => ?_⟩
  · have h := ((hre_deriv 0 y).const_mul (2 / (N : ℝ))).const_add K
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => hf y)
  · exact continuous_const.mul
      (continuous_iff_continuousAt.mpr fun y => (hre_deriv 2 y).continuousAt)
  · have h1 := (Complex.abs_re_le_norm (G 1 y)).trans (hGnorm 1 y)
    have hJ : ∫ t : ℝ, |t| ^ 1 * w t = 1 / s ^ 2 := by simpa [w] using J1 s hs
    rw [hJ] at h1
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / N)]
    calc 2 / (N : ℝ) * |(G 1 y).re| ≤ 2 / N * (2 * (1 / s ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 / (N * s ^ 2) := by field_simp; ring
  · have h1 := (Complex.abs_re_le_norm (G 2 y)).trans (hGnorm 2 y)
    have hJ : ∫ t : ℝ, |t| ^ 2 * w t = Real.sqrt Real.pi / (2 * s ^ 3) := by
      simpa [w, sq_abs] using J2 s hs
    rw [hJ] at h1
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / N)]
    calc 2 / (N : ℝ) * |(G 2 y).re| ≤ 2 / N * (2 * (Real.sqrt Real.pi / (2 * s ^ 3))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 / N * (Real.sqrt Real.pi / (2 * s ^ 3)) := by ring

end LeJEPAAux

theorem solution :
    (∀ (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 < s) (z : Fin N → ℝ) (i : Fin N),
      DifferentiableAt ℝ (fun y => ecfDistance s (Function.update z i y)) (z i) ∧
      |deriv (fun y => ecfDistance s (Function.update z i y)) (z i)| ≤ 4 / (N * s ^ 2)) ∧
    ∃ C : ℝ, ∀ (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 < s) (z : Fin N → ℝ) (i : Fin N),
      ContDiff ℝ 2 (fun y => ecfDistance s (Function.update z i y)) ∧
      |deriv (deriv (fun y => ecfDistance s (Function.update z i y))) (z i)| ≤ C / N * (Real.sqrt Real.pi / (2 * s ^ 3)) := by
  refine ⟨fun N hN s hs z i => ?_, 4, fun N hN s hs z i => ?_⟩
  · obtain ⟨D1, D2, h1, h2, hc, b1, b2⟩ := LeJEPAAux.core N hN s hs z i
    exact ⟨(h1 _).differentiableAt, by rw [(h1 _).deriv]; exact b1 _⟩
  · obtain ⟨D1, D2, h1, h2, hc, b1, b2⟩ := LeJEPAAux.core N hN s hs z i
    have e1 : deriv (fun y => ecfDistance s (Function.update z i y)) = D1 :=
      funext fun y => (h1 y).deriv
    have e2 : deriv D1 = D2 := funext fun y => (h2 y).deriv
    refine ⟨?_, by rw [e1, e2]; exact b2 _⟩
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun y => (h1 y).differentiableAt, by simp, ?_⟩
    rw [e1, contDiff_one_iff_deriv, e2]
    exact ⟨fun y => (h2 y).differentiableAt, hc⟩
