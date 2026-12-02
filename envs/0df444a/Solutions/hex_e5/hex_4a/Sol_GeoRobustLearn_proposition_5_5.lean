-- Prove2me | solution 1 for GeoRobustLearn.proposition_5_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:13:28.547051+00:00
-- url     : https://prove2.me/submissions/1afe1f55-2346-4d25-938c-ebafcc25d41e

import Definitions.hex_c0.hex_20.Def_GeoRobustLearn_OffsetLift
import Definitions.hex_fc.hex_d2.Def_GeoRobustLearn_CertDefect
import Theorems.hex_60.hex_94.Thm_GeoRobustLearn_proposition_5_4
import Theorems.hex_2d.hex_d2.Thm_GeoRobustLearn_fact_5_8

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GeoRobustLearn.Dev.Calc

open GeoLipLearn.Agnostic GeoRobustLearn

theorem lift_add {d : ℕ} (x y : Space d) (a b : ℝ) : lift (x + y) (a + b) = lift x a + lift y b := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc]
  | cast i => simp [lift, Fin.snoc]

theorem lift_smul {d : ℕ} (t : ℝ) (x : Space d) (a : ℝ) : lift (t • x) (t * a) = t • lift x a := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc]
  | cast i => simp [lift, Fin.snoc]

theorem lift_eq_sum {d : ℕ} (u : Space d) (a : ℝ) :
    lift u a = (∑ i : Fin d, u i • EuclideanSpace.single i.castSucc (1:ℝ)) +
      a • EuclideanSpace.single (Fin.last d) (1:ℝ) := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc, EuclideanSpace.single_apply, Fin.castSucc_ne_last]
  | cast i =>
    simp only [lift, Fin.snoc, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [PiLp.single_apply, Fin.castSucc_ne_last]
    · intro b _ hb
      simp [PiLp.single_apply, Fin.castSucc_inj, hb]
    · simp

theorem fderiv_lift {d : ℕ} (L : Space (d+1) →L[ℝ] ℝ) (u : Space d) (a : ℝ) :
    L (lift u a) = (∑ i : Fin d, L (EuclideanSpace.single i.castSucc (1:ℝ)) * u i) +
      a * L (EuclideanSpace.single (Fin.last d) (1:ℝ)) := by
  rw [lift_eq_sum]
  simp [map_add, map_sum, mul_comm]

theorem diff_evalPoly {n : ℕ} (Q : Poly n) : Differentiable ℝ (evalPoly Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have e : evalPoly (MvPolynomial.C a : Poly n) = fun _ => a := by
      ext x; simp [evalPoly]
    rw [e]; exact differentiable_const a
  | add p q hp hq =>
    have e : evalPoly (p + q) = fun x => evalPoly p x + evalPoly q x := by
      ext x; simp [evalPoly]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have hx : Differentiable ℝ (fun x : Space n => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : Space n →L[ℝ] ℝ).differentiable
    have e : evalPoly (p * MvPolynomial.X i) = fun x => evalPoly p x * x i := by
      ext x; simp [evalPoly]
    rw [e]; exact hp.mul hx

theorem cs_bound {d : ℕ} (g : Fin d → ℝ) (u : Space d) :
    ∑ i, g i * u i ≤ Real.sqrt (∑ i, g i ^ 2) * ‖u‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ g (fun i => u i)
  rw [EuclideanSpace.norm_eq]
  simpa using h

theorem cs_bound' {d : ℕ} (g : Fin d → ℝ) (u : Space d) :
    -(Real.sqrt (∑ i, g i ^ 2) * ‖u‖) ≤ ∑ i, g i * u i := by
  have := cs_bound g (-u)
  simp [Finset.sum_neg_distrib, norm_neg] at this
  linarith

theorem mem_segment_param {d : ℕ} (x z : Space d) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    x + t • (z - x) ∈ segment ℝ x z := by
  refine ⟨1 - t, t, by linarith, h0, by ring, ?_⟩
  simp [smul_sub, sub_smul]; abel

/-- derivative of a function along the lifted path -/
theorem path_mvt {d : ℕ} (F : Space (d+1) → ℝ) (hF : Differentiable ℝ F) (x z : Space d) (c : ℝ) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      F (lift z 0) - F (lift x c) =
        fderiv ℝ F (lift (x + t • (z - x)) (c * (1 - t))) (lift (z - x) (-c)) := by
  set v : Space (d+1) := lift (z - x) (-c) with hv
  have hpt : ∀ t : ℝ, lift x c + t • v = lift (x + t • (z - x)) (c * (1 - t)) := by
    intro t
    have : c * (1 - t) = c + t * (-c) := by ring
    rw [this, lift_add, lift_smul]
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (lift x c + t • v))
      (fderiv ℝ F (lift x c + t • v) v) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => lift x c + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add (lift x c)
    exact (hF (lift x c + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => F (lift x c + t • v))
    (fun t => fderiv ℝ F (lift x c + t • v) v) (zero_lt_one)
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  refine ⟨t, ht, ?_⟩
  have e1 : lift x c + (1:ℝ) • v = lift z 0 := by
    rw [hpt]; simp
  simp only [sub_zero, div_one, zero_smul, add_zero, e1] at h
  rw [hpt] at h
  linarith

end GeoRobustLearn.Dev.Calc
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Deriv

open GeoLipLearn.Agnostic GeoRobustLearn

theorem one_add_pow_le (r : ℝ) (hr : 0 ≤ r) (N : ℕ) : (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ N) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + r ^ N) := by
        have : 0 ≤ r ^ N := pow_nonneg hr N
        nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N]
  · calc (1 + r) ^ N ≤ (2 * r) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * r ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + r ^ N) := by
        have : 0 ≤ r ^ N := pow_nonneg hr N
        nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N]

instance gaussianIsGaussian (n : ℕ) : IsGaussian (gaussian n) := by
  unfold gaussian; infer_instance

instance gaussianIsProb (n : ℕ) : IsProbabilityMeasure (gaussian n) := by
  unfold gaussian; infer_instance

theorem integrable_moment (n N : ℕ) :
    Integrable (fun w : Space n => (1 + ‖w‖) ^ N) (gaussian n) := by
  have hm : MemLp (id : Space n → Space n) (N : ℝ≥0∞) (gaussian n) :=
    ProbabilityTheory.IsGaussian.memLp_id (gaussian n) N (by simp)
  have h1 : Integrable (fun w : Space n => ‖w‖ ^ N) (gaussian n) := hm.integrable_norm_pow'
  have h2 : Integrable (fun w : Space n => (2:ℝ) ^ N * (1 + ‖w‖ ^ N)) (gaussian n) :=
    (((integrable_const (1:ℝ)).add h1).const_mul _)
  refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_pow_le _ (norm_nonneg _) N

/-- polynomial growth of a polynomial function and its derivative -/
theorem poly_bound {m : ℕ} (Q : Poly m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ y : Space m,
      |evalPoly Q y| ≤ C * (1 + ‖y‖) ^ N ∧ ‖fderiv ℝ (evalPoly Q) y‖ ≤ C * (1 + ‖y‖) ^ N := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have e : evalPoly (MvPolynomial.C a : Poly m) = fun _ => a := by
      ext x; simp [evalPoly]
    refine ⟨|a|, abs_nonneg _, 0, fun y => ?_⟩
    rw [e]; simp
  | add p q hp hq =>
    obtain ⟨C1, hC1, N1, h1⟩ := hp
    obtain ⟨C2, hC2, N2, h2⟩ := hq
    have e : evalPoly (p + q) = fun x => evalPoly p x + evalPoly q x := by
      ext x; simp [evalPoly]
    refine ⟨C1 + C2, by positivity, max N1 N2, fun y => ?_⟩
    have hy : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have p1 : (1 + ‖y‖) ^ N1 ≤ (1 + ‖y‖) ^ max N1 N2 := pow_le_pow_right₀ hy (le_max_left _ _)
    have p2 : (1 + ‖y‖) ^ N2 ≤ (1 + ‖y‖) ^ max N1 N2 := pow_le_pow_right₀ hy (le_max_right _ _)
    have hdp := Dev.Calc.diff_evalPoly p
    have hdq := Dev.Calc.diff_evalPoly q
    have hf : fderiv ℝ (evalPoly (p + q)) y = fderiv ℝ (evalPoly p) y + fderiv ℝ (evalPoly q) y := by
      rw [e]; exact fderiv_add (hdp y) (hdq y)
    obtain ⟨a1, b1⟩ := h1 y
    obtain ⟨a2, b2⟩ := h2 y
    constructor
    · rw [e]
      calc |evalPoly p y + evalPoly q y| ≤ |evalPoly p y| + |evalPoly q y| := abs_add_le _ _
        _ ≤ C1 * (1 + ‖y‖) ^ N1 + C2 * (1 + ‖y‖) ^ N2 := add_le_add a1 a2
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left p1 hC1, mul_le_mul_of_nonneg_left p2 hC2]
    · rw [hf]
      calc ‖fderiv ℝ (evalPoly p) y + fderiv ℝ (evalPoly q) y‖
          ≤ ‖fderiv ℝ (evalPoly p) y‖ + ‖fderiv ℝ (evalPoly q) y‖ := norm_add_le _ _
        _ ≤ C1 * (1 + ‖y‖) ^ N1 + C2 * (1 + ‖y‖) ^ N2 := add_le_add b1 b2
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left p1 hC1, mul_le_mul_of_nonneg_left p2 hC2]
  | mul_X p i hp =>
    obtain ⟨C1, hC1, N1, h1⟩ := hp
    have e : evalPoly (p * MvPolynomial.X i) = fun x => evalPoly p x * x i := by
      ext x; simp [evalPoly]
    refine ⟨2 * C1, by positivity, N1 + 1, fun y => ?_⟩
    have hy : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hyi : |y i| ≤ ‖y‖ := by
      simpa using PiLp.norm_apply_le y i
    have hdp := Dev.Calc.diff_evalPoly p
    have hproj : Differentiable ℝ (fun x : Space m => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : Space m →L[ℝ] ℝ).differentiable
    have hpow : (1 + ‖y‖) ^ (N1 + 1) = (1 + ‖y‖) ^ N1 * (1 + ‖y‖) := pow_succ _ _
    have hP0 : 0 ≤ (1 + ‖y‖) ^ N1 := by positivity
    obtain ⟨a1, b1⟩ := h1 y
    have hnorm_proj : ‖fderiv ℝ (fun x : Space m => x i) y‖ ≤ 1 := by
      have : fderiv ℝ (fun x : Space m => x i) y = (EuclideanSpace.proj (𝕜 := ℝ) i : Space m →L[ℝ] ℝ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i : Space m →L[ℝ] ℝ).fderiv
      rw [this]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simpa using PiLp.norm_apply_le v i
    constructor
    · rw [e]
      show |evalPoly p y * y i| ≤ _
      rw [abs_mul, hpow]
      have : |y i| ≤ 1 + ‖y‖ := by linarith
      calc |evalPoly p y| * |y i| ≤ (C1 * (1 + ‖y‖) ^ N1) * (1 + ‖y‖) :=
            mul_le_mul a1 this (abs_nonneg _) (by positivity)
        _ ≤ 2 * C1 * ((1 + ‖y‖) ^ N1 * (1 + ‖y‖)) := by
            have : 0 ≤ C1 * ((1 + ‖y‖) ^ N1 * (1 + ‖y‖)) := by positivity
            nlinarith
    · have hf : fderiv ℝ (evalPoly (p * MvPolynomial.X i)) y =
          evalPoly p y • fderiv ℝ (fun x : Space m => x i) y + y i • fderiv ℝ (evalPoly p) y := by
        rw [e]; exact fderiv_mul (hdp y) (hproj y)
      rw [hf, hpow]
      calc ‖evalPoly p y • fderiv ℝ (fun x : Space m => x i) y + y i • fderiv ℝ (evalPoly p) y‖
          ≤ ‖evalPoly p y • fderiv ℝ (fun x : Space m => x i) y‖ + ‖y i • fderiv ℝ (evalPoly p) y‖ :=
            norm_add_le _ _
        _ ≤ |evalPoly p y| * 1 + |y i| * ‖fderiv ℝ (evalPoly p) y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            gcongr
        _ ≤ (C1 * (1 + ‖y‖) ^ N1) * 1 + (1 + ‖y‖) * (C1 * (1 + ‖y‖) ^ N1) := by
            have : |y i| ≤ 1 + ‖y‖ := by linarith
            gcongr
        _ ≤ 2 * C1 * ((1 + ‖y‖) ^ N1 * (1 + ‖y‖)) := by
            have : 0 ≤ C1 * ((1 + ‖y‖) ^ N1) := by positivity
            nlinarith [norm_nonneg y]

end GeoRobustLearn.Dev.Deriv
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Deriv

open GeoLipLearn.Agnostic GeoRobustLearn

theorem sigma_nonneg (s : ℝ) : 0 ≤ sigma s := Real.sqrt_nonneg _

theorem rho_pos' (s : ℝ) : 0 < rho s := Real.exp_pos _

theorem norm_probe_le {n : ℕ} (s : ℝ) (hs : 0 < s) (x w : Space n) :
    ‖probe s x w‖ ≤ rho s * ‖x‖ + sigma s * ‖w‖ := by
  unfold probe
  calc ‖rho s • x + sigma s • w‖ ≤ ‖rho s • x‖ + ‖sigma s • w‖ := norm_add_le _ _
    _ = rho s * ‖x‖ + sigma s * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (rho_pos' s).le,
        Real.norm_of_nonneg (sigma_nonneg s)]

/-- a polynomial-growth domination, uniform in `x ∈ ball z 1` -/
theorem dom_bound {n : ℕ} (s : ℝ) (hs : 0 < s) (z : Space n) (C : ℝ) (hC : 0 ≤ C) (N : ℕ)
    (x w : Space n) (hx : x ∈ Metric.ball z 1) :
    C * (1 + ‖probe s x w‖) ^ N ≤
      (C * (1 + rho s * (‖z‖ + 1) + sigma s) ^ N) * (1 + ‖w‖) ^ N := by
  have hxn : ‖x‖ ≤ ‖z‖ + 1 := by
    have := Metric.mem_ball.1 hx
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' x z
    linarith [norm_sub_rev x z]
  have h1 := norm_probe_le s hs x w
  have hρ := rho_pos' s
  have hσ := sigma_nonneg s
  have : 1 + ‖probe s x w‖ ≤ (1 + rho s * (‖z‖ + 1) + sigma s) * (1 + ‖w‖) := by
    nlinarith [norm_nonneg w, mul_nonneg hρ.le (norm_nonneg z), mul_nonneg (mul_nonneg hρ.le (norm_nonneg w)) (by positivity : (0:ℝ) ≤ ‖z‖ + 1),
      mul_le_mul_of_nonneg_left hxn hρ.le, norm_nonneg x, mul_nonneg hσ (norm_nonneg w)]
  calc C * (1 + ‖probe s x w‖) ^ N
      ≤ C * ((1 + rho s * (‖z‖ + 1) + sigma s) * (1 + ‖w‖)) ^ N := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

theorem hasFDerivAt_ou {n : ℕ} (Q : Poly n) (s : ℝ) (hs : 0 < s) (z : Space n) :
    HasFDerivAt (ou s (evalPoly Q))
      (rho s • ∫ w, fderiv ℝ (evalPoly Q) (probe s z w) ∂gaussian n) z := by
  obtain ⟨C, hC, N, hb⟩ := poly_bound Q
  have hF := Dev.Calc.diff_evalPoly Q
  have hFc : Continuous (evalPoly Q) := hF.continuous
  set B : ℝ := C * (1 + rho s * (‖z‖ + 1) + sigma s) ^ N with hB
  have hbound_int : Integrable (fun w : Space n => B * (1 + ‖w‖) ^ N) (gaussian n) :=
    (integrable_moment n N).const_mul B
  have hprobe_meas : ∀ x : Space n, Measurable (fun w : Space n => probe s x w) := by
    intro x; unfold probe; fun_prop
  have hρ := rho_pos' s
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := gaussian n) (𝕜 := ℝ)
    (F := fun x w => evalPoly Q (probe s x w))
    (F' := fun x w => rho s • fderiv ℝ (evalPoly Q) (probe s x w))
    (x₀ := z) (s := Metric.ball z 1) (bound := fun w => B * (1 + ‖w‖) ^ N)
    (Metric.ball_mem_nhds z one_pos)
    (Filter.Eventually.of_forall fun x => (hFc.comp (by unfold probe; fun_prop)).aestronglyMeasurable)
    (by
      refine hbound_int.mono' (hFc.comp (by unfold probe; fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]
      exact le_trans (hb _).1 (dom_bound s hs z C hC N z w (Metric.mem_ball_self one_pos)))
    ((((measurable_fderiv ℝ (evalPoly Q)).comp (hprobe_meas z)).const_smul (rho s)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w x hx => by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      calc rho s * ‖fderiv ℝ (evalPoly Q) (probe s x w)‖
          ≤ 1 * (C * (1 + ‖probe s x w‖) ^ N) := by
            apply mul_le_mul _ (hb _).2 (norm_nonneg _) zero_le_one
            unfold rho; rw [Real.exp_le_one_iff]; linarith
        _ ≤ _ := by rw [one_mul]; exact dom_bound s hs z C hC N x w hx)
    hbound_int
    (Filter.Eventually.of_forall fun w x _ => by
      have h1 : HasFDerivAt (fun x : Space n => probe s x w) (rho s • ContinuousLinearMap.id ℝ (Space n)) x := by
        unfold probe
        exact ((hasFDerivAt_id x).const_smul (rho s)).add_const (sigma s • w)
      have h2 := (hF (probe s x w)).hasFDerivAt.comp x h1
      exact h2.congr_fderiv (by ext v; simp))
  rw [integral_smul] at key
  exact key

end GeoRobustLearn.Dev.Deriv
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Deriv

open GeoLipLearn.Agnostic GeoRobustLearn

end GeoRobustLearn.Dev.Deriv

namespace GeoRobustLearn

open GeoLipLearn.Agnostic

end GeoRobustLearn
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GeoRobustLearn.Dev.Calc

open GeoLipLearn.Agnostic

theorem prop52_general (d : ℕ) (F : Space (d+1) → ℝ) (hF : Differentiable ℝ F)
    (x z : Space d) (r β : ℝ)
    (hr : ‖z - x‖ ≤ r) (hβ : 0 ≤ β)
    (hdef : ∀ y ∈ segment ℝ x z, ∀ a ∈ Set.Icc (-r) r,
      certDefect F (lift y a) ≤ β) :
    F (lift x (-r)) - β * r ≤ F (lift z 0) ∧
    F (lift z 0) ≤ F (lift x r) + β * r := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hr
  have hn := norm_nonneg (z - x)
  constructor
  · obtain ⟨t, ht, h⟩ := path_mvt F hF x z (-r)
    rw [fderiv_lift] at h
    have hd' := hdef _ (mem_segment_param x z t ht.1.le ht.2.le) (-r * (1 - t))
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    set p := lift (x + t • (z - x)) (-r * (1 - t))
    have hcs := cs_bound' (fun i : Fin d => fderiv ℝ (F) p
      (EuclideanSpace.single i.castSucc (1:ℝ))) (z - x)
    have hG : Real.sqrt (∑ i : Fin d, (fderiv ℝ (F) p
      (EuclideanSpace.single i.castSucc (1:ℝ))) ^ 2) = gradXNorm (F) p := rfl
    have hA : offsetDeriv (F) p = fderiv ℝ (F) p
      (EuclideanSpace.single (Fin.last d) (1:ℝ)) := rfl
    have hmax : gradXNorm (F) p - offsetDeriv (F) p ≤ β :=
      le_trans (le_max_right _ _) hd'
    have hG0 : 0 ≤ gradXNorm (F) p := Real.sqrt_nonneg _
    rw [hG] at hcs
    rw [← hA] at h
    have h1 : gradXNorm (F) p * ‖z - x‖ ≤ gradXNorm (F) p * r :=
      mul_le_mul_of_nonneg_left hr hG0
    have h2 : r * (gradXNorm (F) p - offsetDeriv (F) p) ≤ r * β :=
      mul_le_mul_of_nonneg_left hmax hr0
    simp only [neg_neg] at h
    nlinarith
  · obtain ⟨t, ht, h⟩ := path_mvt F hF x z r
    rw [fderiv_lift] at h
    have hd' := hdef _ (mem_segment_param x z t ht.1.le ht.2.le) (r * (1 - t))
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    set p := lift (x + t • (z - x)) (r * (1 - t))
    have hcs := cs_bound (fun i : Fin d => fderiv ℝ (F) p
      (EuclideanSpace.single i.castSucc (1:ℝ))) (z - x)
    have hG : Real.sqrt (∑ i : Fin d, (fderiv ℝ (F) p
      (EuclideanSpace.single i.castSucc (1:ℝ))) ^ 2) = gradXNorm (F) p := rfl
    have hA : offsetDeriv (F) p = fderiv ℝ (F) p
      (EuclideanSpace.single (Fin.last d) (1:ℝ)) := rfl
    have hmax : gradXNorm (F) p - offsetDeriv (F) p ≤ β :=
      le_trans (le_max_right _ _) hd'
    have hG0 : 0 ≤ gradXNorm (F) p := Real.sqrt_nonneg _
    rw [hG] at hcs
    rw [← hA] at h
    have h1 : gradXNorm (F) p * ‖z - x‖ ≤ gradXNorm (F) p * r :=
      mul_le_mul_of_nonneg_left hr hG0
    have h2 : r * (gradXNorm (F) p - offsetDeriv (F) p) ≤ r * β :=
      mul_le_mul_of_nonneg_left hmax hr0
    have e : -(-r) = r := by ring
    nlinarith

end GeoRobustLearn.Dev.Calc
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.P55

open GeoLipLearn.Agnostic GeoRobustLearn

theorem norm_sq_lift {d : ℕ} (w : Space d) (a : ℝ) : ‖lift w a‖ ^ 2 = ‖w‖ ^ 2 + a ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity), Fin.sum_univ_castSucc]
  simp [lift, Fin.snoc]

theorem lift_sub_zero {d : ℕ} (z x : Space d) (a : ℝ) : lift z a - lift x 0 = lift (z - x) a := by
  have := Dev.Calc.lift_add (z - x) x a 0
  rw [sub_add_cancel, add_zero] at this
  rw [this]; abel

theorem measurable_certDefect {n : ℕ} (F : Space (n+1) → ℝ) : Measurable (certDefect F) := by
  have h1 : ∀ v : Space (n+1), Measurable (fun z : Space (n+1) => fderiv ℝ F z v) := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ F)
  unfold certDefect gradXNorm offsetDeriv
  exact measurable_const.max
    ((Finset.measurable_sum _ fun i _ => (h1 _).pow_const 2).sqrt.sub (h1 _))

end GeoRobustLearn.Dev.P55

namespace GeoRobustLearn

open GeoLipLearn.Agnostic

theorem chk_proposition_5_5 (d : ℕ) (hd : 1 ≤ d) (Q : GeoLipLearn.Agnostic.Poly (d+1))
    (s : ℝ) (hs : 0 < s)
    (x : Space d) (r : ℝ) (hr : 0 ≤ r)
    (hcert : ouLin s (fun w => certDefect (evalPoly Q) w ^ 2) (lift x 0) ≤
      ENNReal.ofReal (Real.exp (-2 * r ^ 2 / sigma s ^ 2))) :
    (∀ z : Space d, ‖z - x‖ ≤ r → ∀ a ∈ Set.Icc (-r) r,
      certDefect (ou s (evalPoly Q)) (lift z a) ≤ 1) ∧
    (∀ z : Space d, ‖z - x‖ ≤ r →
      ou s (evalPoly Q) (lift x (-r)) - r ≤ ou s (evalPoly Q) (lift z 0) ∧
      ou s (evalPoly Q) (lift z 0) ≤ ou s (evalPoly Q) (lift x r) + r) := by
  have hσ : 0 < sigma s := by
    unfold sigma
    apply Real.sqrt_pos.2
    have : Real.exp (-2 * s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hG : Differentiable ℝ (ou s (evalPoly Q)) := fun z =>
    (Dev.Deriv.hasFDerivAt_ou Q s hs z).differentiableAt
  have part1 : ∀ z : Space d, ‖z - x‖ ≤ r → ∀ a ∈ Set.Icc (-r) r,
      certDefect (ou s (evalPoly Q)) (lift z a) ≤ 1 := by
    intro z hz a ha
    have h54 := GeoRobustLearn.proposition_5_4 d hd Q s hs (lift z a)
    have h58 := GeoRobustLearn.fact_5_8 (d+1) (by omega) s hs (certDefect (evalPoly Q))
      (fun y => le_max_left _ _) (Dev.P55.measurable_certDefect _) (lift x 0) (lift z a)
    have hn : ‖lift z a - lift x 0‖ ^ 2 ≤ 2 * r ^ 2 := by
      rw [Dev.P55.lift_sub_zero, Dev.P55.norm_sq_lift]
      have h1 : ‖z - x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      have h2 : a ^ 2 ≤ r ^ 2 := by nlinarith [ha.1, ha.2]
      linarith
    have h3 : ouLin s (fun y => certDefect (evalPoly Q) y ^ 2) (lift x 0) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.exp (-(r ^ 2 / sigma s ^ 2))) := by
      calc _ ≤ (ENNReal.ofReal (Real.exp (-2 * r ^ 2 / sigma s ^ 2))) ^ (1 / 2 : ℝ) := by
            gcongr
        _ = _ := by
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
            congr 2
            ring
    have h4 : ENNReal.ofReal (certDefect (ou s (evalPoly Q)) (lift z a)) ≤ 1 := by
      calc _ ≤ _ := h54.trans h58
        _ ≤ ENNReal.ofReal (Real.exp (-(r ^ 2 / sigma s ^ 2))) *
              ENNReal.ofReal (Real.exp (‖lift z a - lift x 0‖ ^ 2 / (2 * sigma s ^ 2))) := by
            gcongr
        _ = ENNReal.ofReal (Real.exp (-(r ^ 2 / sigma s ^ 2) +
              ‖lift z a - lift x 0‖ ^ 2 / (2 * sigma s ^ 2))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        _ ≤ 1 := by
            rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
            have : ‖lift z a - lift x 0‖ ^ 2 / (2 * sigma s ^ 2) ≤ r ^ 2 / sigma s ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg (sigma s)]
            linarith
    exact (ENNReal.ofReal_le_one).1 h4
  refine ⟨part1, fun z hz => ?_⟩
  have hseg : ∀ y ∈ segment ℝ x z, ‖y - x‖ ≤ r := by
    intro y hy
    have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr
    have hz' : z ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hz
    have := (convex_closedBall x r).segment_subset hx hz' hy
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have := Dev.Calc.prop52_general d (ou s (evalPoly Q)) hG x z r 1 hz zero_le_one
    (fun y hy a ha => part1 y (hseg y hy) a ha) |>.imp id id
  constructor <;> linarith [this.1, this.2]

end GeoRobustLearn
end

theorem solution : type_of% @GeoRobustLearn.chk_proposition_5_5 := @GeoRobustLearn.chk_proposition_5_5
