-- Prove2me | solution 1 for HumanAIProd.example_E_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:47.881652+00:00
-- url     : https://prove2.me/submissions/75f38057-27cd-4f76-85a0-8f5aed771ac8

import Mathlib
import Definitions.hex_33.hex_67.Def_HumanAIProd_Convex

open HumanAIProd Set Filter MDPFinance.FinancialMarkets

private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩

private lemma firstOrder (f d : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (d x) x) (hd : Continuous d)
    (hm : StrictAntiOn d (Ici 0)) {R : ℝ} (hR : 0 ≤ R) (hr : d R < 0) :
    0 ≤ largestMaximizer f ∧ largestMaximizer f ≤ R ∧ d (largestMaximizer f) ≤ 0 ∧
      (0 < largestMaximizer f → d (largestMaximizer f) = 0) := by
  obtain ⟨x,hx,h0,he⟩ : ∃ x ∈ Icc (0:ℝ) R, d x ≤ 0 ∧ (0 < x → d x = 0) := by
    by_cases h : d 0 ≤ 0
    · exact ⟨0, ⟨le_rfl,hR⟩,h,fun hl => (lt_irrefl _ hl).elim⟩
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hR hd.continuousOn (show 0 ∈ Icc (d R) (d 0) from
      ⟨hr.le, (not_le.mp h).le⟩)
    exact ⟨x,hx,hx'.le,fun _ => hx'⟩
  have diff : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have down : StrictAntiOn f (Ici x) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) diff.continuous.continuousOn
    intro y hy
    rw [interior_Ici,mem_Ioi] at hy
    rw [(hf y).deriv]
    exact (hm hx.1 (hx.1.trans hy.le) hy).trans_le h0
  have up : StrictMonoOn f (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) diff.continuous.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    rw [(hf y).deriv, ← he (hy.1.trans hy.2)]
    exact hm hy.1.le hx.1 hy.2
  have eq : largestMaximizer f = x := by
    refine identify f x hx.1 ?_ (fun y hy => down (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy)
    intro y hy
    rcases le_total y x with h | h
    · exact up.monotoneOn ⟨hy,h⟩ ⟨hx.1,le_rfl⟩ h
    · exact down.antitoneOn (mem_Ici.mpr le_rfl) h h
  rw [eq]
  exact ⟨hx.1,hx.2,h0,he⟩

private lemma posSlope {p c : ℝ → ℝ} (h : IsConvexModel p c) (x : ℝ) (hx : 0 ≤ x) :
    0 < deriv p x := by
  have hy : x < x+1 := by linarith
  have hl := h.p_mono hx (hx.trans hy.le) hy
  apply lt_trans _ (h.p_concave.slope_lt_of_hasDerivAt hx (hx.trans hy.le) hy (h.p_diff x).hasDerivAt)
  rw [slope_def_field]
  exact div_pos (sub_pos.2 hl) (sub_pos.2 hy)

private lemma optimalQ {p c : ℝ → ℝ} {s q a x R : ℝ} (h : IsConvexModel p c)
    (hs : 0 ≤ s) (hq : 0 < q) (hq' : q < 1) (ha : 0 ≤ a) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hlt : deriv p x < deriv c R) :
    let e := effortCq p c s a q
    let d := q * deriv p (s+e+a) + (1-q) * deriv p (s+e) - deriv c e
    0 ≤ e ∧ e ≤ x+R ∧ d ≤ 0 ∧ (0 < e → d = 0) := by
  have P := h.p_concave.strictAntiOn_deriv (fun t _ => h.p_diff t)
  have C := h.c_convex.strictMonoOn_deriv (fun t _ => h.c_diff t)
  apply firstOrder (fun e => q*p (s+e+a) + (1-q)*p (s+e) - c e)
    (fun e => q * deriv p (s+e+a) + (1-q) * deriv p (s+e) - deriv c e) _ _ _ (add_nonneg hx hR)
  · have h1 := P.antitoneOn hx (show 0 ≤ s+(x+R)+a by linarith) (by linarith)
    have h2 := P.antitoneOn hx (show 0 ≤ s+(x+R) by linarith) (by linarith)
    have h3 := C.monotoneOn hR (add_nonneg hx hR) (by linarith)
    linarith only [hlt,h3,mul_le_mul_of_nonneg_left h1 hq.le,
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hq'.le)]
  · intro e
    have he := (hasDerivAt_id' e).const_add s
    simpa [Function.comp_def] using! ((((h.p_diff (s+e+a)).hasDerivAt.comp e
      (he.add_const a)).const_mul q).add (((h.p_diff (s+e)).hasDerivAt.comp e he).const_mul (1-q))).sub
      (h.c_diff e).hasDerivAt
  · have hp := h.p_diff2.continuous
    have hc := h.c_diff2.continuous
    fun_prop
  · intro i hi j hj hij
    have hi' := add_nonneg hs hi
    have hj' := add_nonneg hs hj
    exact sub_lt_sub (add_lt_add (mul_lt_mul_of_pos_left
      (P (add_nonneg hi' ha) (add_nonneg hj' ha) (by linarith)) hq)
      (mul_lt_mul_of_pos_left (P hi' hj' (by linarith)) (sub_pos.2 hq'))) (C hi hj hij)

theorem solution :
    (∀ p c : ℝ → ℝ, IsConvexModel p c → OmegaProd p → OmegaCost c → ConditionE4 p c) ∧
      OmegaProd (fun x => ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) ∧
      (ContDiff ℝ 3 (fun x : ℝ => 1 - Real.exp (-x ^ 2)) ∧
        ∃ B1 : ℝ, 0 < B1 ∧ ∀ x : ℝ, 0 < x →
          B1 ≤ deriv (arrowPrattCoefficient (fun x : ℝ => 1 - Real.exp (-x ^ 2))) x) := by
  refine ⟨?_,?_,?_⟩
  · rintro p c h ⟨_,B,hB,hl⟩ ⟨hc,_⟩ s hs q hq hq'
    obtain ⟨x,R,hx,hR,hlt⟩ := h.limits
    let F := fun e : ℝ => deriv (deriv c) e / ((1-q)*deriv p (s+e))
    have hcd : ContDiff ℝ 2 (deriv c) := hc.deriv'
    have hcd' : ContDiff ℝ 1 (deriv (deriv c)) := hcd.deriv'
    have hF : ContinuousOn F (Icc 0 (x+R)) := by
      apply ContinuousOn.div hcd'.continuous.continuousOn
      · exact continuousOn_const.mul (h.p_diff2.continuous.comp (continuous_const.add continuous_id)).continuousOn
      · exact fun e he => (mul_pos (sub_pos.2 hq') (posSlope h _ (add_nonneg hs he.1))).ne'
    obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (add_nonneg hx hR)) hF
    have hd : DifferentiableOn ℝ (arrowPrattCoefficient p) (Ici 0) := by
      intro y hy
      exact (differentiableAt_of_deriv_ne_zero (hB.trans_le (hl y hy)).ne').differentiableWithinAt
    refine ⟨max 0 ((F u+1)/B),fun a ha => ?_⟩
    obtain ⟨ha0,ha'⟩ := max_le_iff.mp ha
    obtain ⟨he,he',_⟩ := optimalQ h hs hq hq' ha0 hx hR hlt
    have hm' : F (effortCq p c s a q) ≤ F u := hm ⟨he,he'⟩
    have hlow := (convex_Ici (0:ℝ)).mul_sub_le_image_sub_of_le_deriv hd.continuousOn
      (hd.mono interior_subset) (fun y hy => hl y (interior_subset hy))
      _ (add_nonneg hs he) _ (add_nonneg (add_nonneg hs he) ha0) (by linarith)
    apply lt_of_le_of_lt hm'
    linarith only [hlow,(div_le_iff₀ hB).1 ha']
  · let f := fun y : ℝ => Real.exp (-y^2)
    let g := fun x : ℝ => ∫ t in (0:ℝ)..x, f t
    have hf : Continuous f := by unfold f; fun_prop
    have hd (x : ℝ) : HasDerivAt g (f x) x := intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have he : deriv g = f := funext fun x => (hd x).deriv
    have hA : arrowPrattCoefficient g = fun x => 2*x := by
      funext x
      have h1 : HasDerivAt f (f x * (-(2*x))) x := by
        simpa [f] using! (((hasDerivAt_id' x).pow 2).neg.exp)
      unfold arrowPrattCoefficient
      rw [he,h1.deriv]
      have hfx : 0 < f x := Real.exp_pos _
      field_simp
    change OmegaProd g
    refine ⟨?_,2,by norm_num,?_⟩
    · apply (contDiff_succ_iff_deriv (n:=2)).mpr
      refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
      rw [he]
      unfold f
      fun_prop
    · intro x hx
      rw [hA,((hasDerivAt_id' x).const_mul 2).deriv]
      simp
  · let p := fun x : ℝ => 1 - Real.exp (-x^2)
    have hd (x : ℝ) : HasDerivAt p (2*x*Real.exp (-x^2)) x := by
      convert! ((((hasDerivAt_id' x).pow 2).neg.exp).const_sub 1) using 1
      simp only [Pi.neg_apply,Pi.pow_apply]
      ring
    have hd' : deriv p = fun x => 2*x*Real.exp (-x^2) := funext fun x => (hd x).deriv
    refine ⟨by fun_prop,2,by norm_num,?_⟩
    intro x hx
    have he : arrowPrattCoefficient p =ᶠ[nhds x] fun y => 2*y - 1/y := by
      filter_upwards [lt_mem_nhds hx] with y hy
      change 0 < y at hy
      have h2 : HasDerivAt (fun x : ℝ => 2*x*Real.exp (-x^2))
          (2*Real.exp (-y^2)+2*y*(Real.exp (-y^2)* -(2*y))) y := by
        simpa using! (((hasDerivAt_id' y).const_mul 2).mul (((hasDerivAt_id' y).pow 2).neg.exp))
      unfold arrowPrattCoefficient
      rw [hd',h2.deriv]
      have hpos := Real.exp_pos (-y^2)
      field_simp
      ring
    have h := ((hasDerivAt_id' x).const_mul 2).sub
      ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne')
    change 2 ≤ deriv (arrowPrattCoefficient p) x
    rw [(h.congr_of_eventuallyEq he).deriv]
    simp only [mul_one,zero_mul,zero_sub,neg_div,sub_neg_eq_add]
    exact le_add_of_nonneg_right (by positivity)
