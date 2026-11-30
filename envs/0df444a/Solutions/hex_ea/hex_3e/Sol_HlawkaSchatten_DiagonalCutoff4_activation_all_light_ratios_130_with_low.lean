-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_all_light_ratios_130_with_low
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T06:28:56.939452+00:00
-- url     : https://prove2.me/submissions/cb9cffe3-53ae-463f-920f-ccbd7642acc8

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

namespace HlawkaTwoPlusTwo

open Filter Set
open scoped Topology

noncomputable def signedPower (r x : ℝ) : ℝ := if 0 ≤ x then x^r else -(-x)^r

theorem signedPower_of_nonpos {r x : ℝ} (hr : 0 < r) (hx : x ≤ 0) :
    signedPower r x = -(-x)^r := by
  by_cases h : x = 0
  · subst x
    simp [signedPower,Real.zero_rpow hr.ne']
  · simp [signedPower,(lt_of_le_of_ne hx h).not_ge]

/-- Convexity orders equal-length power increments. -/
theorem translated_power_difference {r c x y : ℝ} (hr : 1 ≤ r)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (c+x)^r-x^r ≤ (c+y)^r-y^r := by
  rcases hxy.eq_or_lt with h | h
  · simp [h]
  let a := (y-x)/(c+y-x)
  let b := c/(c+y-x)
  have hd : 0<c+y-x := by linarith
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr h.le) hd.le
  have hb : 0≤b := div_nonneg hc hd.le
  have hab : a+b=1 := by dsimp only [a,b]; field_simp; ring
  have hleft : a*x+b*(c+y)=c+x := by dsimp only [a,b]; field_simp; ring
  have hright : b*x+a*(c+y)=y := by dsimp only [a,b]; field_simp; ring
  have hy : 0 ≤ c+y := add_nonneg hc (hx.trans h.le)
  have h₁ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) ha hb hab
  have h₂ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) hb ha (by linarith only [hab])
  simp only [smul_eq_mul,hleft,hright] at h₁ h₂
  nlinarith only [h₁,h₂,congrArg (fun z : ℝ ↦ z*x^r) hab,
    congrArg (fun z : ℝ ↦ z*(c+y)^r) hab]

theorem power_superadditive {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^r+y^r ≤ (x+y)^r := by
  have h := translated_power_difference (r:=r) (c:=x) (x:=0) (y:=y) hr hx le_rfl hy
  simp only [add_zero,Real.zero_rpow (zero_lt_one.trans_le hr).ne',sub_zero] at h
  linarith only [h]

private theorem abs_power_derivative (x : ℝ) {p : ℝ} (hp : 2 < p) :
    HasDerivAt (fun t : ℝ ↦ |t|^p) (p*signedPower (p-1) x) x := by
  have hPos (t : ℝ) (ht : 0 < t) : t^(p-2)*t=t^(p-1) := by
    calc
      _ = t^(p-2)*t^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht, show p-2+1=p-1 by ring]
  have hEq : |x|^(p-2)*x = signedPower (p-1) x := by
    rcases lt_trichotomy x 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg,signedPower_of_nonpos (by linarith) hneg.le, ← hPos (-x) (neg_pos.mpr hneg)]
      ring
    · subst x
      simp [signedPower,Real.zero_rpow (by linarith : p-1 ≠ 0)]
    · rw [abs_of_pos hpos,signedPower,if_pos hpos.le,hPos x hpos]
  convert hasDerivAt_abs_rpow x (by linarith : 1<p) using 1
  rw [mul_assoc,hEq]

private theorem signedPower_factor {r x : ℝ} (hr : 1<r) :
    signedPower r x=x*|x|^(r-1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos (by linarith) h.le,abs_of_neg h,
      show (-x)^r=(-x)^(1:ℝ)*(-x)^(r-1) by rw [← Real.rpow_add (neg_pos.mpr h)]; congr 1; ring,
      Real.rpow_one]
    ring
  · simp [h,signedPower,Real.zero_rpow (by linarith : r≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,
      show x^r=x^(1:ℝ)*x^(r-1) by rw [← Real.rpow_add h]; congr 1; ring,
      Real.rpow_one]

theorem signedPower_derivative {r x : ℝ} (hr : 1<r) :
    HasDerivAt (signedPower r) (r*|x|^(r-1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have d := ((Real.hasDerivAt_rpow_const (p := r) (x := -x)
      (Or.inl (neg_ne_zero.mpr h.ne))).comp x (hasDerivAt_id x).neg).neg
    have near : ∀ᶠ y in 𝓝 x, y<0 := isOpen_Iio.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ -(-y)^r) := by
      filter_upwards [near] with y hy
      exact signedPower_of_nonpos (by linarith) hy.le
    rw [abs_of_neg h]
    convert d.congr_of_eventuallyEq same using 1 <;> first | rfl | simp
  · subst x
    have rpos : 0<r-1 := by linarith
    have cont : Continuous (fun y : ℝ ↦ |y|^(r-1)) := continuous_abs.rpow_const (fun _ ↦ Or.inr rpos.le)
    have limit : Tendsto (fun y : ℝ ↦ |y|^(r-1)) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
      have at_zero := (cont.continuousAt (x := (0:ℝ))).continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
      simpa only [ContinuousWithinAt,abs_zero,Real.zero_rpow rpos.ne'] using at_zero
    rw [abs_zero,Real.zero_rpow rpos.ne',mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    refine limit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y≠0 := hy
    simp [signedPower_factor hr,smul_eq_mul,hy']
  · have d := Real.hasDerivAt_rpow_const (p := r) (x := x) (Or.inl h.ne')
    have near : ∀ᶠ y in 𝓝 x, 0<y := isOpen_Ioi.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ y^r) := by
      filter_upwards [near] with y hy
      simp [signedPower,hy.le]
    rw [abs_of_pos h]
    exact d.congr_of_eventuallyEq same


/-- The perspective of the power function along a line in mass and value. -/
noncomputable def powPerspective (p a b x v t : ℝ) : ℝ :=
  (a+b*t)*|(x+v*t)/(a+b*t)|^p

noncomputable def powPerspectiveDeriv (p a b x v t : ℝ) : ℝ :=
  b*|(x+v*t)/(a+b*t)|^p +
    p*(v*a-b*x)/(a+b*t)*signedPower (p-1) ((x+v*t)/(a+b*t))

private theorem affine_derivative (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a+b*s) b t := by
  convert ((hasDerivAt_id t).const_mul b).const_add a using 1 <;> first | rfl | simp

private theorem affine_quotient_derivative (a b x v t : ℝ) (h : a+b*t≠0) :
    HasDerivAt (fun s : ℝ ↦ (x+v*s)/(a+b*s)) ((v*a-b*x)/(a+b*t)^2) t := by
  convert (affine_derivative x v t).div (affine_derivative a b t) h using 1 <;> first | rfl | ring

theorem powPerspective_hasDerivAt (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspective p a b x v) (powPerspectiveDeriv p a b x v t) t := by
  let y := (x+v*t)/(a+b*t)
  have d := (affine_derivative a b t).mul
    ((abs_power_derivative y hp).comp t (affine_quotient_derivative a b x v t hm.ne'))
  convert d using 1 <;> try rfl
  dsimp [powPerspectiveDeriv,y]
  field_simp [hm.ne']

theorem powPerspective_hasDerivAt2 (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspectiveDeriv p a b x v)
      (p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3) t := by
  let y := (x+v*t)/(a+b*t)
  have quotient := affine_quotient_derivative a b x v t hm.ne'
  have one := ((abs_power_derivative y hp).comp t quotient).const_mul b
  have inner := ((hasDerivAt_const t (p*(v*a-b*x))).div (affine_derivative a b t) hm.ne')
  have two := inner.mul ((signedPower_derivative (x := y) (r := p-1) (by linarith)).comp t quotient)
  convert one.add two using 1 <;> try rfl
  dsimp [y]
  rw [show p-1-1=p-2 by ring]
  field_simp [hm.ne']
  ring


theorem powPerspective_tangent {p a b x v s : ℝ} (hp : 2<p) (hs : 0≤s)
    (hm : ∀ t ∈ Icc 0 s, 0<a+b*t) :
    powPerspective p a b x v 0+s*powPerspectiveDeriv p a b x v 0≤powPerspective p a b x v s := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  let F := powPerspective p a b x v
  let D := powPerspectiveDeriv p a b x v
  let DD (t : ℝ) := p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3
  have d t ht : HasDerivAt F (D t) t := powPerspective_hasDerivAt p a b x v t hp (hm t ht)
  have dd t ht : HasDerivAt D (DD t) t := powPerspective_hasDerivAt2 p a b x v t hp (hm t ht)
  have cv : ConvexOn ℝ (Icc 0 s) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 s) (fun t ht ↦ (d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (d t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (dd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        dsimp only [DD]
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)) (pow_nonneg (hm t (interior_subset ht)).le _))
  have slope := cv.le_slope_of_hasDerivAt (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩)
    (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h (d 0 ⟨le_rfl,hs⟩)
  rw [slope_def_field,sub_zero] at slope
  have scaled := (le_div_iff₀ h).mp slope
  change F 0+s*D 0≤F s
  linarith only [scaled]


theorem signedPower_mul_self {r x : ℝ} (hr : 0<r) : signedPower r x*x=|x|^(r+1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos hr h.le,abs_of_neg h,Real.rpow_add (neg_pos.mpr h),Real.rpow_one]
    ring
  · simp [h,Real.zero_rpow (by linarith : r+1≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,Real.rpow_add h,Real.rpow_one]

theorem zero_strip_first_variation {p u b F y c : ℝ} (hp : 2<p) (hu : 0<u) :
    powPerspectiveDeriv p u (-u) F (-c*y) 0 -
      powPerspectiveDeriv p u (b-u) F ((1-c)*y) 0 =
    (p-1)*b*|F/u|^p-p*y*signedPower (p-1) (F/u) := by
  have moment := signedPower_mul_self (x := F/u) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring] at moment
  unfold powPerspectiveDeriv
  simp only [mul_zero,add_zero]
  rw [← moment]
  field_simp [hu.ne']
  ring


theorem signedPower_strong_monotone {r x y : ℝ} (hr : 1≤r) (hxy : x≤y) :
    (2:ℝ)^(1-r)*(y-x)^r≤signedPower r y-signedPower r x := by
  have hr₀ : 0<r := zero_lt_one.trans_le hr
  have hgap : 0≤y-x := sub_nonneg.mpr hxy
  have hc : (2:ℝ)^(1-r)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hdiff := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hgap r)
  rw [one_mul] at hdiff
  by_cases hx : 0≤x
  · simp only [signedPower,if_pos hx,if_pos (hx.trans hxy)]
    have h := power_superadditive hr hx hgap
    rw [show x+(y-x)=y by ring] at h
    linarith only [h,hdiff]
  by_cases hy : y≤0
  · rw [signedPower_of_nonpos hr₀ hy,signedPower_of_nonpos hr₀ (hxy.trans hy)]
    have h := power_superadditive hr (neg_nonneg.mpr hy) hgap
    rw [show -y+(y-x)= -x by ring] at h
    linarith only [h,hdiff]
  · have hx' := neg_nonneg.mpr (le_of_not_ge hx)
    have hy' := (le_of_not_ge hy : 0≤y)
    have convex := (convexOn_rpow hr).2 (show -x∈Ici 0 from hx') (show y∈Ici 0 from hy')
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at convex
    rw [show (1/2:ℝ)* -x+1/2*y=(y-x)/2 by ring,Real.div_rpow hgap (by norm_num)] at convex
    have scale : (2:ℝ)^(1-r)=2/(2:ℝ)^r := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
    rw [scale,div_mul_eq_mul_div,signedPower_of_nonpos hr₀ (le_of_not_ge hx),signedPower,if_pos hy']
    rw [show 2*(y-x)^r/(2:ℝ)^r=2*((y-x)^r/(2:ℝ)^r) by ring]
    linarith only [convex]

private theorem power_bregman_of_le {p a b : ℝ} (hp : 2<p) (hab : a≤b) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*(b-a)^p≤|b|^p := by
  rcases hab.eq_or_lt with h | h
  · subst b
    simp [Real.zero_rpow (by linarith : p≠0)]
  let C := (2:ℝ)^(2-p)
  let F (t : ℝ) := |t|^p-|a|^p-p*signedPower (p-1) a*(t-a)-C*(t-a)^p
  have df (t : ℝ) : HasDerivAt F
      (p*signedPower (p-1) t-p*signedPower (p-1) a-C*(p*(t-a)^(p-1))) t := by
    have linear := (hasDerivAt_id t).sub_const a
    have constant := (abs_power_derivative t hp).sub_const (|a|^p)
    have power := (Real.hasDerivAt_rpow_const (x := t-a) (p := p) (Or.inr (by linarith))).comp t linear
    convert (constant.sub (linear.const_mul (p*signedPower (p-1) a))).sub (power.const_mul C) using 1 <;>
      first | rfl | ring
  have mono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t _ ↦ (df t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (df t).hasDerivWithinAt)
    intro t ht
    have hat : a≤t := (interior_subset ht).1
    have bound := signedPower_strong_monotone (r := p-1) (by linarith) hat
    rw [show 1-(p-1)=2-p by ring] at bound
    change C*(t-a)^(p-1)≤_ at bound
    have scaled := mul_le_mul_of_nonneg_left bound (by linarith : 0≤p)
    nlinarith only [scaled]
  have hF : F a≤F b := mono ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h.le
  dsimp only [F,C] at hF
  simp only [sub_self,mul_zero,Real.zero_rpow (by linarith : p≠0)] at hF
  linarith only [hF]

/-- A uniform lower bound for the power divergence, valid across zero. -/
theorem power_bregman {p a b : ℝ} (hp : 2<p) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*|b-a|^p≤|b|^p := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact power_bregman_of_le hp h
  · have hNeg := power_bregman_of_le hp (neg_le_neg h)
    rw [abs_neg,abs_neg,show -b-(-a)=a-b by ring] at hNeg
    rw [abs_of_nonpos (sub_nonpos.mpr h),show -(b-a)=a-b by ring]
    simp only [signedPower_factor (show 1<p-1 by linarith),abs_neg] at hNeg ⊢
    nlinarith only [hNeg]



end HlawkaTwoPlusTwo

end

section

open Set
open scoped BigOperators

namespace HlawkaDualInterpolation

theorem convex_negative_power {r : ℝ} (hr : r≤0) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ ↦ x^r) := by
  have slope (x : ℝ) (hx : 0<x) : HasDerivAt (fun x : ℝ ↦ x^r) (r*x^(r-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have differentiable : DifferentiableOn ℝ (fun x : ℝ ↦ x^r) (Ioi 0) :=
    fun x hx ↦ (slope x hx).differentiableAt.differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi (0:ℝ)) differentiable.continuousOn
  · simpa only [interior_Ioi] using differentiable
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(slope x hx).deriv,(slope y hy).deriv]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hr

theorem negative_power_tangent {r x c : ℝ} (hr : r≤0) (hx : 0<x) (hc : 0<c) :
    c^r+(r*c^(r-1))*(x-c)≤x^r := by
  have convex := convex_negative_power hr
  have derivative : HasDerivAt (fun t : ℝ ↦ t^r) (r*c^(r-1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc.ne')
  rcases lt_trichotomy c x with h | h | h
  · have secant := convex.le_slope_of_hasDerivAt (by exact hc) (by exact hx) h derivative
    rw [slope_def_field] at secant
    have inequality := (le_div_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]
  · subst x
    simp
  · have secant := convex.slope_le_of_hasDerivAt (by exact hx) (by exact hc) h derivative
    rw [slope_def_field] at secant
    have inequality := (div_le_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]

private theorem quadratic_derivative (M x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (M/2)*y^2) (M*x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul (M/2) using 1 <;> first | rfl | (simp only [id_eq]; ring)

private theorem concave_sub_quadratic {lo hi M : ℝ} {F D DD : ℝ → ℝ}
    (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    ConcaveOn ℝ (Icc lo hi) (fun x : ℝ ↦ F x-(M/2)*x^2) := by
  have linear (x : ℝ) : HasDerivAt (fun y : ℝ ↦ M*y) M x := by
    simpa using (hasDerivAt_id x).const_mul M
  exact
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x ↦ D x-M*x) (f'' := fun x ↦ DD x-M)
      (convex_Icc lo hi) (hF.sub ((continuous_const.mul (continuous_id.pow 2)).continuousOn))
      (fun x hx ↦ (hD x hx).sub (quadratic_derivative M x).hasDerivWithinAt)
      (fun x hx ↦ (hDD x hx).sub (linear x).hasDerivWithinAt)
      (fun x hx ↦ sub_nonpos.mpr (hBound x hx))

/-- An upper bound on the second derivative controls the loss from using
endpoint lower bounds. -/
theorem lower_chord_of_second_derivative {lo hi M t : ℝ} {F D DD : ℝ → ℝ}
    (hInt : lo≤hi) (ht : 0≤t) (ht₁ : t≤1) (hM : 0≤M) (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    (1-t)*F lo+t*F hi-M*(hi-lo)^2/8 ≤ F ((1-t)*lo+t*hi) := by
  have concave := concave_sub_quadratic hF hD hDD hBound
  have h := concave.2 (show lo ∈ Icc lo hi from ⟨le_rfl,hInt⟩) (show hi ∈ Icc lo hi from ⟨hInt,le_rfl⟩)
    (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at h
  have hVariance : (1-t)*lo^2+t*hi^2-((1-t)*lo+t*hi)^2=t*(1-t)*(hi-lo)^2 := by ring
  have hMax : t*(1-t)≤1/4 := by nlinarith only [sq_nonneg (t-1/2)]
  have hScale := mul_le_mul_of_nonneg_left hMax (mul_nonneg (by positivity : 0≤M/2) (sq_nonneg (hi-lo)))
  nlinarith only [h,hScale,congrArg (fun x : ℝ ↦ M/2*x) hVariance]

theorem upper_taylor_of_second_derivative {s M : ℝ} {F D DD : ℝ → ℝ}
    (hs : 0≤s) (hF : ContinuousOn F (Icc 0 s)) (hD₀ : HasDerivAt F (D 0) 0)
    (hD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt F (D x) (interior (Icc 0 s)) x)
    (hDD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt D (DD x) (interior (Icc 0 s)) x)
    (hBound : ∀ x ∈ interior (Icc 0 s), DD x≤M) :
    F s≤F 0+s*D 0+(M/2)*s^2 := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  have concave := concave_sub_quadratic hF hD hDD hBound
  have secant := concave.slope_le_of_hasDerivAt
    (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩) (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h
    (hD₀.sub (quadratic_derivative M 0))
  rw [slope_def_field,sub_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero,mul_zero,sub_zero] at secant
  have scaled := (div_le_iff₀ h).mp secant
  linarith only [scaled]


/-- A lower bound on the scalar cap from the light weight and a cyclic trial. -/
theorem light_cap_lower {q K w : ℝ} (hq : 1≤q) (hK : 1≤K) (hw : 0≤w) (hw₂ : w≤1/2) :
    1+q*((1-2*w)*(1-1/K))≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  have Kpos : 0<K := zero_lt_one.trans_le hK
  have inv_nonneg : 0≤1/K := div_nonneg zero_le_one Kpos.le
  have inv_le : 1/K≤1 := (div_le_iff₀ Kpos).2 (by simpa using hK)
  have bi := (convexOn_rpow hq).2 (show (1/K)∈Ici 0 from inv_nonneg)
    (show (2-1/K)∈Ici 0 by exact sub_nonneg.mpr (inv_le.trans (by norm_num)))
    hw (by linarith : 0≤1-w) (by ring : w+(1-w)=1)
  simp only [smul_eq_mul] at bi
  have change_mean : w*(1/K)+(1-w)*(2-1/K)=1+(1-2*w)*(1-1/K) := by ring
  rw [change_mean] at bi
  have mean_change : 0≤(1-2*w)*(1-1/K) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr inv_le)
  exact (one_add_mul_self_le_rpow_one_add (by linarith only [mean_change]) hq).trans bi


theorem light_cap_centered_quadratic {q K w : ℝ} (hqL : 1≤q) (hqU : q≤2)
    (hK : 1≤K) (hw : w≤1/2) :
    1+(q*(q-1)/2)*(1-1/K)^2≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  let d := 1-1/K
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hd : 0≤d := sub_nonneg.mpr ((div_le_iff₀ hK₀).2 (by simpa using hK))
  have hd₁ : d<1 := by dsimp only [d]; linarith only [one_div_pos.mpr hK₀]
  let F (t : ℝ) := ((1-t)^q+(1+t)^q)/2
  let D (t : ℝ) := (-q*(1-t)^(q-1)+q*(1+t)^(q-1))/2
  let DD (t : ℝ) := q*(q-1)*((1-t)^(q-2)+(1+t)^(q-2))/2
  have positive {t : ℝ} (ht : t∈Icc 0 d) : 0<1-t ∧ 0<1+t :=
    ⟨sub_pos.mpr (ht.2.trans_lt hd₁),by linarith only [ht.1]⟩
  have leftSide (t : ℝ) (ht : t∈Icc 0 d) (r : ℝ) :
      HasDerivAt (fun z : ℝ ↦ (1-z)^r) (-r*(1-t)^(r-1)) t := by
    simpa using (((hasDerivAt_id t).const_sub 1).rpow_const (p := r) (Or.inl (positive ht).1.ne'))
  have rightSide (t : ℝ) (ht : t∈Icc 0 d) (r : ℝ) :
      HasDerivAt (fun z : ℝ ↦ (1+z)^r) (r*(1+t)^(r-1)) t := by
    simpa using (((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl (positive ht).2.ne'))
  have first (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt F (D t) t :=
    ((leftSide t ht q).add (rightSide t ht q)).div_const 2
  have second (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt D (DD t) t := by
    have h := (((leftSide t ht (q-1)).const_mul (-q)).add
      ((rightSide t ht (q-1)).const_mul q)).div_const 2
    have identity : DD t=((-q)*(-(q-1)*(1-t)^(q-1-1))+q*((q-1)*(1+t)^(q-1-1)))/2 := by
      dsimp only [DD]
      rw [show q-1-1=q-2 by ring]
      ring
    rw [identity]
    exact h
  have bound (t : ℝ) (ht : t∈Icc 0 d) : q*(q-1)≤DD t := by
    have nq : q-2≤0 := sub_nonpos.mpr hqU
    have a := negative_power_tangent nq (positive ht).1 (zero_lt_one : (0:ℝ)<1)
    have b := negative_power_tangent nq (positive ht).2 (zero_lt_one : (0:ℝ)<1)
    simp only [Real.one_rpow, mul_one] at a b
    have average : 1≤((1-t)^(q-2)+(1+t)^(q-2))/2 := by linarith only [a,b]
    have h := mul_le_mul_of_nonneg_left average (by positivity : 0≤q*(q-1))
    dsimp only [DD]
    linarith only [h]
  have taylor := upper_taylor_of_second_derivative (M := -(q*(q-1))) hd
    (fun t ht ↦ (first t ht).neg.continuousAt.continuousWithinAt)
    (first 0 ⟨le_rfl,hd⟩).neg
    (fun t ht ↦ (first t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ (second t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ neg_le_neg (bound t (interior_subset ht)))
  simp only [Pi.neg_apply,show F 0=1 by simp [F], show D 0=0 by simp [D],neg_zero,mul_zero,add_zero] at taylor
  have centered : 1+q*(q-1)/2*d^2≤F d := by linarith only [taylor]
  have rise := Real.rpow_le_rpow (positive (t := d) ⟨hd,le_rfl⟩).1.le
    (by linarith only [hd] : 1-d≤1+d) (zero_le_one.trans hqL)
  have weighted := mul_le_mul_of_nonneg_left rise (show 0≤1/2-w by linarith only [hw])
  have shifted : F d≤w*(1-d)^q+(1-w)*(1+d)^q := by
    dsimp only [F]
    linarith only [weighted]
  rw [show 1-d=1/K by dsimp only [d]; ring,show 1+d=2-1/K by dsimp only [d]; ring] at shifted
  exact centered.trans shifted


end HlawkaDualInterpolation

end

section

open Set HlawkaTwoPlusTwo HlawkaDualInterpolation

namespace HlawkaDualTwoLightPower

set_option autoImplicit false

noncomputable def divergence (p b h : ℝ) : ℝ :=
  |b+h|^p-|b|^p-p*signedPower (p-1) b*h

private theorem line_deriv {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ |b+h*x|^p) (p*h*signedPower (p-1) (b+h*t)) t := by
  have hFun : powPerspective p 1 0 b h = (fun x : ℝ ↦ |b+h*x|^p) := by
    funext x
    simp [powPerspective]
  have d := powPerspective_hasDerivAt p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa [powPerspectiveDeriv] using d

private theorem line_deriv2 {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) (p*(p-1)*h^2*|b+h*t|^(p-2)) t := by
  have hFun : powPerspectiveDeriv p 1 0 b h = (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) := by
    funext x
    simp [powPerspectiveDeriv]
  have d := powPerspective_hasDerivAt2 p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa using d

theorem divergence_nonneg {p b h : ℝ} (hp : 2<p) : 0≤divergence p b h := by
  have hT := powPerspective_tangent (p := p) (a := 1) (b := 0) (x := b) (v := h) (s := 1)
    hp zero_le_one (by intro t _; norm_num)
  simp [powPerspective,powPerspectiveDeriv] at hT
  unfold divergence
  nlinarith only [hT]

theorem divergence_upper_of_endpoints {p b h R : ℝ} (hp : 2<p)
    (hStart : |b|≤R) (hEnd : |b+h|≤R) :
    divergence p b h≤(p*(p-1)/2)*h^2*R^(p-2) := by
  let M := p*(p-1)*h^2*R^(p-2)
  have continuous : ContinuousOn (fun x : ℝ ↦ |b+h*x|^p) (Icc 0 1) :=
    fun _ _ ↦ (line_deriv hp).continuousAt.continuousWithinAt
  have bound (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      p*(p-1)*h^2*|b+h*x|^(p-2)≤M := by
    have ht := interior_subset hx
    have ab : |b+h*x|≤R := calc
      _ = |(1-x)*b+x*(b+h)| := by congr 1; ring
      _ ≤ |(1-x)*b|+|x*(b+h)| := abs_add_le ..
      _ = (1-x)*|b|+x*|b+h| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      _ ≤ (1-x)*R+x*R := add_le_add (mul_le_mul_of_nonneg_left hStart (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hEnd ht.1)
      _ = R := by ring
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ab (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
  have hT := upper_taylor_of_second_derivative (s := (1:ℝ)) (M := M) zero_le_one
    continuous (line_deriv (b := b) (h := h) (t := 0) hp)
    (fun t _ ↦ (line_deriv (t := t) hp).hasDerivWithinAt)
    (fun t _ ↦ (line_deriv2 (t := t) hp).hasDerivWithinAt) bound
  simp only [mul_one,mul_zero,add_zero,one_pow,one_mul] at hT
  unfold divergence
  dsimp [M] at hT
  linarith only [hT,show p*h*signedPower (p-1) b=p*signedPower (p-1) b*h by ring,
    show p*(p-1)*h^2*R^(p-2)/2=(p*(p-1)/2)*h^2*R^(p-2) by ring]

theorem divergence_upper {p b h : ℝ} (hp : 2<p) :
    divergence p b h≤(p*(p-1)/2)*h^2*(|b|+|h|)^(p-2) :=
  divergence_upper_of_endpoints hp (le_add_of_nonneg_right (abs_nonneg h)) (abs_add_le ..)

private theorem nonnegative_align {p b h : ℝ} (hp : 2<p) (hb : 0≤b) (hh : 0≤h) :
    h^2*(|b|+|h|)^(p-2)≤divergence p b h := by
  let C := h^2*(b+h)^(p-2)
  let F (x : ℝ) := |b+h*x|^p-C*x^p
  let D (x : ℝ) := p*h*signedPower (p-1) (b+h*x)-C*(p*x^(p-1))
  let DD (x : ℝ) := p*(p-1)*h^2*|b+h*x|^(p-2)-C*(p*(p-1)*x^(p-2))
  have d (t : ℝ) : HasDerivAt F (D t) t :=
    (line_deriv hp).sub ((Real.hasDerivAt_rpow_const (Or.inr (by linarith))).const_mul C)
  have dd (t : ℝ) : HasDerivAt D (DD t) t := by
    have hpower := Real.hasDerivAt_rpow_const (x := t) (p := p-1) (Or.inr (by linarith))
    have raw := (line_deriv2 (p := p) (b := b) (h := h) (t := t) hp).sub ((hpower.const_mul p).const_mul C)
    rw [show p-1-1=p-2 by ring] at raw
    convert raw using 1 <;> first | rfl | (dsimp only [DD]; ring)
  have bound (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) : -DD x≤0 := by
    obtain ⟨hx0,hx1⟩ := interior_subset hx
    have hrel : x*(b+h)≤ |b+h*x| := by
      rw [abs_of_nonneg (add_nonneg hb (mul_nonneg hh hx0))]
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr hx1)]
    have gap := Real.rpow_le_rpow (mul_nonneg hx0 (add_nonneg hb hh)) hrel (by linarith : 0≤p-2)
    rw [Real.mul_rpow hx0 (add_nonneg hb hh)] at gap
    have scaled := mul_le_mul_of_nonneg_left gap
      (mul_nonneg (mul_nonneg (by linarith : 0≤p) (by linarith : 0≤p-1)) (sq_nonneg h))
    dsimp [DD,C]
    nlinarith only [scaled]
  have hT := upper_taylor_of_second_derivative (s := (1:ℝ)) (M := 0) zero_le_one
    (fun t _ ↦ (d t).neg.continuousAt.continuousWithinAt) (d 0).neg
    (fun t _ ↦ (d t).neg.hasDerivWithinAt) (fun t _ ↦ (dd t).neg.hasDerivWithinAt) bound
  simp [F,D,Real.zero_rpow (by linarith : p≠0),Real.zero_rpow (by linarith : p-1≠0)] at hT
  rw [abs_of_nonneg hb,abs_of_nonneg hh]
  change C≤divergence p b h
  unfold divergence
  nlinarith only [hT]

theorem divergence_aligned_lower {p b h : ℝ} (hp : 2<p) (hAlign : 0≤b*h) :
    h^2*(|b|+|h|)^(p-2)≤divergence p b h := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have hh : h≤0 := by
      by_contra! hbad
      exact (not_lt_of_ge hAlign) (mul_neg_of_neg_of_pos hb hbad)
    have hT := nonnegative_align hp (neg_nonneg.mpr hb.le) (neg_nonneg.mpr hh)
    have hSigned : signedPower (p-1) (-b)=-signedPower (p-1) b := by
      rw [signedPower_of_nonpos (by linarith : 0<p-1) hb.le]
      simp [signedPower,neg_nonneg.mpr hb.le]
    have hNeg : divergence p (-b) (-h)=divergence p b h := by
      unfold divergence
      rw [← neg_add,abs_neg,abs_neg,hSigned]
      ring
    rw [hNeg,abs_neg,abs_neg,neg_sq] at hT
    exact hT
  · subst b
    rw [divergence,abs_zero,zero_add,zero_add,Real.zero_rpow (by linarith : p≠0)]
    have hSigned : signedPower (p-1) (0:ℝ)=0 := by
      simp [signedPower,Real.zero_rpow (by linarith : p-1≠0)]
    rw [hSigned,mul_zero,zero_mul,sub_zero,sub_zero,← sq_abs,← Real.rpow_two]
    rcases eq_or_lt_of_le (abs_nonneg h) with h0 | h0
    · rw [← h0,Real.zero_rpow (by norm_num : (2:ℝ)≠0),zero_mul,
        Real.zero_rpow (by linarith : p≠0)]
    · rw [← Real.rpow_add h0,show (2:ℝ)+(p-2)=p by ring]
  · have hh : 0≤h := by
      by_contra! hbad
      exact (not_lt_of_ge hAlign) (mul_neg_of_pos_of_neg hb hbad)
    exact nonnegative_align hp hb.le hh

private theorem power_quadratic_envelope {p z : ℝ} (hp : 2<p) (hz : 0≤z) :
    z^2≤1-2/p+(2/p)*z^p := by
  have ppos : 0<p := by linarith
  have weight : 0≤1-2/p := sub_nonneg.mpr ((div_le_iff₀ ppos).2 (by linarith))
  have amgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1-2/p) (w₂ := 2/p) (p₁ := 1) (p₂ := z^p) weight (by positivity)
    zero_le_one (Real.rpow_nonneg hz p) (by ring)
  rw [Real.one_rpow,one_mul,← Real.rpow_mul hz,
    show p*(2/p)=2 by field_simp [ppos.ne'],Real.rpow_two,mul_one] at amgm
  exact amgm

theorem maximum_quadratic_minus_power {p A B t : ℝ} (hp : 2<p)
    (hA : 0<A) (hB : 0<B) (ht : 0≤t) :
    A*t^2-B*t^p≤(1-2/p)*A*(2*A/(p*B))^(2/(p-2)) := by
  have ppos : 0<p := by linarith
  have rpos : 0<p-2 := by linarith
  let base := 2*A/(p*B)
  let T := base^(1/(p-2))
  have hbase : 0<base := by dsimp [base]; positivity
  have hT : 0<T := Real.rpow_pos_of_pos hbase _
  have hCritical : T^(p-2)=base := by
    dsimp [T]
    rw [← Real.rpow_mul hbase.le,show (1/(p-2))*(p-2)=1 by field_simp [rpos.ne'],Real.rpow_one]
  have hpSplit : T^p=T^2*T^(p-2) := by
    rw [← Real.rpow_two,← Real.rpow_add hT,show (2:ℝ)+(p-2)=p by ring]
  have coeff : B*T^p=(2/p)*A*T^2 := by
    rw [hpSplit,hCritical]
    dsimp [base]
    field_simp [ppos.ne',hB.ne']
  have hT2 : T^2=base^(2/(p-2)) := by
    rw [← Real.rpow_two,show T=base^(1/(p-2)) from rfl,← Real.rpow_mul hbase.le]
    congr 1
    ring
  let z := t/T
  have hz : 0≤z := div_nonneg ht hT.le
  have htEq : t=T*z := by dsimp [z]; field_simp [hT.ne']
  have htSq : t^2=T^2*z^2 := by rw [htEq,mul_pow]
  have htPow : t^p=T^p*z^p := by rw [htEq,Real.mul_rpow hT.le hz]
  have sub := power_quadratic_envelope hp hz
  calc
    _ = (A*T^2)*(z^2-(2/p)*z^p) := by
      rw [htSq,htPow,show B*(T^p*z^p)=(B*T^p)*z^p by ring,coeff]
      ring
    _ ≤ (A*T^2)*(1-2/p) :=
      mul_le_mul_of_nonneg_left (by linarith only [sub]) (mul_nonneg hA.le (sq_nonneg T))
    _ = _ := by rw [hT2]; ring


end HlawkaDualTwoLightPower

end

section

open Set MeasureTheory HlawkaTwoPlusTwo HlawkaDualTwoLightPower

namespace HlawkaDualTwoLightIntegral

set_option autoImplicit false

noncomputable def remainderIntegrand (p b h t : ℝ) : ℝ :=
  (1-t)*(p*(p-1)*h^2*|b+h*t|^(p-2))

theorem divergence_integral {p b h : ℝ} (hp : 2<p) :
    divergence p b h=∫ t in (0:ℝ)..1,remainderIntegrand p b h t := by
  let F := powPerspective p 1 0 b h
  let D := powPerspectiveDeriv p 1 0 b h
  let DD (t : ℝ) := p*(p-1)*h^2*|b+h*t|^(p-2)
  have d (t : ℝ) : HasDerivAt F (D t) t :=
    powPerspective_hasDerivAt p 1 0 b h t hp (by norm_num)
  have dd (t : ℝ) : HasDerivAt D (DD t) t := by
    simpa [DD] using powPerspective_hasDerivAt2 p 1 0 b h t hp (by norm_num)
  have hD : Continuous D := continuous_iff_continuousAt.2 fun t ↦ (dd t).continuousAt
  have hDD : Continuous DD := by
    dsimp [DD]
    have base : Continuous (fun t : ℝ ↦ |b+h*t|) := by fun_prop
    exact (base.rpow_const (fun _ ↦ Or.inr (by linarith))).const_mul _
  have hLinear : Continuous (fun t : ℝ ↦ 1-t) := by fun_prop
  have dLinear (t : ℝ) : HasDerivAt (fun x : ℝ ↦ 1-x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have byParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (u := fun t : ℝ ↦ 1-t) (u' := fun _ : ℝ ↦ -1) (v := D) (v' := DD)
    hLinear.continuousOn hD.continuousOn (fun t _ ↦ dLinear t) (fun t _ ↦ dd t)
    (continuous_const.intervalIntegrable 0 1) (hDD.intervalIntegrable 0 1)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ ↦ d t) (hD.intervalIntegrable 0 1)
  change (∫ t in (0:ℝ)..1,remainderIntegrand p b h t) = (1-1)*D 1-(1-0)*D 0-
    ∫ t in (0:ℝ)..1,(-1:ℝ)*D t at byParts
  rw [intervalIntegral.integral_const_mul,ftc] at byParts
  unfold divergence
  simp [F,D,powPerspective,powPerspectiveDeriv] at byParts
  nlinarith only [byParts]

private theorem continuous_remainder {p : ℝ} (hp : 2<p) (b h : ℝ) :
    Continuous (remainderIntegrand p b h) := by
  unfold remainderIntegrand
  have base : Continuous (fun t : ℝ ↦ |b+h*t|^ (p-2)) := by
    apply Continuous.rpow_const (by fun_prop)
    intro t
    exact Or.inr (by linarith)
  fun_prop

private theorem quarter_integral : (∫ t in (0:ℝ)..(1/4:ℝ),1-t)=7/32 := by
  let F (t : ℝ) := t-t^2/2
  have d (t : ℝ) : HasDerivAt F (1-t) t := by
    have dt := (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)
    convert dt using 1 <;> first | rfl | (simp [F] <;> ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := fun t : ℝ ↦ 1-t)
    (a := (0:ℝ)) (b := 1/4) (fun t _ ↦ d t)
    ((show Continuous (fun t : ℝ ↦ 1-t) by fun_prop).intervalIntegrable 0 _)
  norm_num [F] at h
  exact h

theorem divergence_base_quadratic {p b h : ℝ} (hp : 2<p)
    (hs : (1/2:ℝ)≤p*(p-1)*(7/32)*(1/2:ℝ)^(p-2)) :
    (1/2)*h^2*|b|^(p-2)≤divergence p b h := by
  let q := p-2
  have hq : 0<q := by dsimp [q]; linarith
  have absb := abs_nonneg b
  have absh := abs_nonneg h
  have hW : 0≤p*(p-1)*h^2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg h)
  by_cases hSmall : |h|≤2*|b|
  · let K := p*(p-1)*h^2*(|b|/2)^q
    let g := remainderIntegrand p b h
    have cg : Continuous g := continuous_remainder hp b h
    have c1 := cg.intervalIntegrable (μ := volume) 0 (1/4)
    have c2 := cg.intervalIntegrable (μ := volume) (1/4) 1
    have hg0 (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤g t :=
      mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg hW (Real.rpow_nonneg (abs_nonneg _) _))
    have upper : 0≤∫ t in (1/4:ℝ)..1,g t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ hg0 t ⟨by linarith [ht.1],ht.2⟩
    have lower := intervalIntegral.integral_mono_on (a := (0:ℝ)) (b := 1/4) (by norm_num)
      ((show Continuous (fun t : ℝ ↦ K*(1-t)) by fun_prop).intervalIntegrable 0 (1/4)) c1
      (fun t ht ↦ by
        have hb₀ : |b|/2≤ |b+h*t| := by
          have triangle := abs_add_le (b+h*t) (-(h*t))
          rw [show b+h*t+ -(h*t)=b by ring,abs_neg,abs_mul,abs_of_nonneg ht.1] at triangle
          have hControl : |h| * t≤ |b|/2 := calc
            _ ≤ |h| * (1/4) := mul_le_mul_of_nonneg_left ht.2 absh
            _ ≤ _ := by linarith only [hSmall]
          linarith only [triangle,hControl]
        have hb₁ := Real.rpow_le_rpow (by positivity : 0≤ |b|/2) hb₀ hq.le
        have hb₂ := mul_le_mul_of_nonneg_left hb₁ hW
        have hb₃ := mul_le_mul_of_nonneg_left hb₂ (show 0≤1-t by linarith [ht.2])
        dsimp [K,g,remainderIntegrand,q] at *
        nlinarith only [hb₃])
    rw [intervalIntegral.integral_const_mul,quarter_integral] at lower
    rw [divergence_integral hp,← intervalIntegral.integral_add_adjacent_intervals c1 c2]
    change _≤(∫ t in (0:ℝ)..(1/4:ℝ),g t)+(∫ t in (1/4:ℝ)..1,g t)
    have hScale : (1/2)*h^2*|b|^q≤K*(7/32) := by
      have div := Real.div_rpow absb (by norm_num : (0:ℝ)≤2) (z := q)
      have inv : (1/2:ℝ)^q=1/(2:ℝ)^q := by rw [Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow]
      rw [inv] at hs
      have hNonneg := mul_nonneg (sq_nonneg h) (Real.rpow_nonneg absb q)
      have hCarry := mul_le_mul_of_nonneg_right hs hNonneg
      dsimp [K]
      rw [div]
      dsimp [q] at hCarry ⊢
      simp only [div_eq_mul_inv,one_mul] at hCarry ⊢
      nlinarith only [hCarry]
    nlinarith only [lower,upper,hScale]
  · have hLarge : 2*|b|≤ |h| := (lt_of_not_ge hSmall).le
    have hb₀ : |b|≤ |h|/2 := by linarith
    have hb₁ := Real.rpow_le_rpow absb hb₀ hq.le
    have hB := power_bregman (a := b) (b := b+h) hp
    rw [show b+h-b=h by ring] at hB
    have hb : (2:ℝ)^(2-p)*|h|^p≤divergence p b h := by unfold divergence; linarith only [hB]
    have hm : |h|≠0 := by intro h0; linarith only [h0,lt_of_not_ge hSmall,absb]
    have pos : 0 < |h| := lt_of_le_of_ne absh hm.symm
    have factor : (|h|/2)^q*h^2=(2:ℝ)^(2-p)*|h|^p := by
      rw [Real.div_rpow absh (by norm_num : (0:ℝ)≤2),← sq_abs,← Real.rpow_two,
        div_mul_eq_mul_div,← Real.rpow_add pos,show q+2=p by dsimp [q]; ring,
        show 2-p=-q by dsimp [q]; ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      ring
    have goal := mul_le_mul_of_nonneg_right hb₁ (sq_nonneg h)
    rw [factor] at goal
    change (1/2)*h^2*|b|^q≤_
    have nonneg := mul_nonneg (sq_nonneg h) (Real.rpow_nonneg absb q)
    nlinarith only [goal,hb,nonneg]


end HlawkaDualTwoLightIntegral

end

section

open Set

namespace HlawkaDualTwoLight

set_option autoImplicit false

noncomputable def perspective (F : ℝ → ℝ) (m y : ℝ) : ℝ := m*F (y/m)

theorem perspective_mix {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F)
    {a b m n x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hm : 0<m) (hn : 0<n)
    (hab : a+b=1) :
    perspective F (a*m+b*n) (a*x+b*y)≤a*perspective F m x+b*perspective F n y := by
  let M := a*m+b*n
  have hM : 0<M := by
    rcases ha.eq_or_lt with h | h
    · have hb' : b=1 := by linarith
      simpa [M,← h,hb'] using hn
    · exact add_pos_of_pos_of_nonneg (mul_pos h hm) (mul_nonneg hb hn.le)
  have hmass : a*m/M+b*n/M=1 := by rw [← add_div]; exact div_self hM.ne'
  have hpoint : (a*m/M)*(x/m)+(b*n/M)*(y/n)=(a*x+b*y)/M := by
    field_simp [hM.ne',hm.ne',hn.ne'] <;> ring
  have hj := hF.2 (mem_univ (x/m)) (mem_univ (y/n))
    (div_nonneg (mul_nonneg ha hm.le) hM.le)
    (div_nonneg (mul_nonneg hb hn.le) hM.le) hmass
  simp only [smul_eq_mul,hpoint] at hj
  unfold perspective
  change M*F ((a*x+b*y)/M)≤a*(m*F (x/m))+b*(n*F (y/n))
  calc
    _ ≤ M*((a*m/M)*F (x/m)+(b*n/M)*F (y/n)) := mul_le_mul_of_nonneg_left hj hM.le
    _ = (M*(a*m/M))*F (x/m)+(M*(b*n/M))*F (y/n) := by ring
    _ = _ := by
      rw [show M*(a*m/M)=a*m by field_simp [hM.ne'],show M*(b*n/M)=b*n by field_simp [hM.ne']]
      ring

noncomputable def heavy (F : ℝ → ℝ) (δ u : ℝ) : ℝ :=
  (perspective F (1+δ) u+perspective F (1-δ) (-u))/2

noncomputable def paired (F : ℝ → ℝ) (δ ζ h : ℝ) : ℝ := heavy F (-ζ*δ) h

private theorem mass_pos {δ ζ : ℝ} (hδ : |δ|<1) (hζ : |ζ|≤1) :
    0<1 + -ζ*δ ∧ 0<1- -ζ*δ := by
  have h : |-ζ*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |ζ| * |δ| ≤ 1 * |δ| := mul_le_mul_of_nonneg_right hζ (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ
  exact ⟨by linarith only [(abs_lt.mp h).1],by linarith only [(abs_lt.mp h).2]⟩

theorem paired_mix {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F) {δ s t u v a b : ℝ}
    (hδ : |δ|<1) (hs : |s|≤1) (ht : |t|≤1) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    paired F δ (a*s+b*t) (a*u+b*v)≤a*paired F δ s u+b*paired F δ t v := by
  obtain ⟨hs₀,hs₁⟩ := mass_pos hδ hs
  obtain ⟨ht₀,ht₁⟩ := mass_pos hδ ht
  have h0 := perspective_mix hF ha hb hs₀ ht₀ hab (x := u) (y := v)
  have h1 := perspective_mix hF ha hb hs₁ ht₁ hab (x := -u) (y := -v)
  have l0 : a*(1 + -s*δ)+b*(1 + -t*δ)=1 + -(a*s+b*t)*δ := by
    linear_combination hab
  have l1 : a*(1- -s*δ)+b*(1- -t*δ)=1- -(a*s+b*t)*δ := by
    linear_combination hab
  rw [l0] at h0
  rw [l1,show a*(-u)+b*(-v)=-(a*u+b*v) by ring] at h1
  unfold paired heavy
  nlinarith only [h0,h1]

private theorem paired_zero {F : ℝ → ℝ} (h0 : F 0=0) (δ : ℝ) : paired F δ 0 0=0 := by
  simp [paired,heavy,perspective,h0]

private theorem paired_one (F : ℝ → ℝ) (δ u : ℝ) : paired F δ 1 (-u)=heavy F δ u := by
  simp only [paired,heavy,neg_mul,one_mul,sub_neg_eq_add,neg_neg]
  rw [show 1 + -δ=1-δ by ring,add_comm]

private theorem paired_neg_one (F : ℝ → ℝ) (δ u : ℝ) : paired F δ (-1) u=heavy F δ u := by
  simp [paired]

theorem paired_contract {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F) (h0 : F 0=0)
    {δ ζ u : ℝ} (hδ : |δ|<1) (hζ : |ζ|≤1) :
    paired F δ ζ (-ζ*u)≤ |ζ| * heavy F δ u := by
  have hAbs : 0≤|ζ| := abs_nonneg _
  have hComp := sub_nonneg.mpr hζ
  have hmass : |ζ|+(1-|ζ|)=1 := by ring
  rcases le_or_gt 0 ζ with h | h
  · have claim := paired_mix hF hδ (s := 1) (t := 0) (u := -u) (v := 0)
        (by norm_num) (by norm_num) hAbs hComp hmass
    simpa only [mul_one,mul_zero,add_zero,abs_of_nonneg h,mul_neg,← neg_mul,
      paired_zero h0,paired_one] using claim
  · have claim := paired_mix hF hδ (s := -1) (t := 0) (u := u) (v := 0)
        (by norm_num) (by norm_num) hAbs hComp hmass
    simpa only [abs_of_neg h,mul_neg,mul_one,neg_neg,mul_zero,add_zero,
      paired_zero h0,paired_neg_one] using claim

theorem paired_perturb {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F)
    {δ η u v : ℝ} (hδ : |δ|<1) (hη : |η|<1) :
    paired F δ η (v-η*u)≤ |η| * heavy F δ u+(1-|η|)*paired F δ 0 (v/(1-|η|)) := by
  have eps : 0<1-|η| := sub_pos.mpr hη
  have hsum : |η|+(1-|η|)=1 := by ring
  have scaled : (1-|η|)*(v/(1-|η|))=v := by field_simp [eps.ne']
  rcases le_or_gt 0 η with h | h
  · have mix := paired_mix hF hδ (s := 1) (t := 0) (u := -u) (v := v/(1-|η|))
      (by norm_num) (by norm_num) (abs_nonneg η) eps.le hsum
    have e0 : |η| * 1 + (1-|η|)*0 = η := by simp [abs_of_nonneg h]
    have e1 : |η| * -u + (1-|η|)*(v/(1-|η|)) = v-η*u := by
      rw [scaled,abs_of_nonneg h]
      ring
    simpa only [e0,e1,paired_one] using mix
  · have mix := paired_mix hF hδ (s := -1) (t := 0) (u := u) (v := v/(1-|η|))
      (by norm_num) (by norm_num) (abs_nonneg η) eps.le hsum
    have e0 : |η| * (-1) + (1-|η|)*0 = η := by simp [abs_of_neg h]
    have e1 : |η| * u + (1-|η|)*(v/(1-|η|)) = v-η*u := by
      rw [scaled,abs_of_neg h]
      ring
    simpa only [e0,e1,paired_neg_one] using mix


end HlawkaDualTwoLight

end

section

open Set HlawkaTwoPlusTwo HlawkaDualTwoLight HlawkaDualTwoLightPower

namespace HlawkaDualTwoLightMoment

set_option autoImplicit false

theorem divergence_convex {p g : ℝ} (hp : 2<p) : ConvexOn ℝ univ (divergence p g) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc hMass
  simp only [smul_eq_mul]
  have hArg : g+(a*x+c*y)=a*(g+x)+c*(g+y) := by linear_combination -g*hMass
  have triangle : |a*(g+x)+c*(g+y)|≤a*|g+x|+c*|g+y| := by
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hc] using abs_add_le (a*(g+x)) (c*(g+y))
  have h1 := Real.rpow_le_rpow (abs_nonneg _) triangle (by linarith : 0≤p)
  have h2 := (convexOn_rpow (by linarith : 1≤p)).2 (abs_nonneg (g+x)) (abs_nonneg (g+y)) ha hc hMass
  simp only [smul_eq_mul] at h2
  have h := h1.trans h2
  rw [← hArg] at h
  have mass : (a+c)*|g|^p=|g|^p := by rw [hMass,one_mul]
  unfold divergence
  nlinarith only [h,mass]

theorem power_subadd {e c a b : ℝ} (he : 0≤e) (hc : 1≤c)
    (hpow : (2:ℝ)^(e-1)≤c) (ha : 0≤a) (hb : 0≤b) :
    (a+b)^e≤c*(a^e+b^e) := by
  by_cases h : e≤1
  · have ha' := Real.rpow_add_le_add_rpow ha hb he h
    have hsum := add_nonneg (Real.rpow_nonneg ha e) (Real.rpow_nonneg hb e)
    exact ha'.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hsum)
  · have h0 := NNReal.rpow_add_le_mul_rpow_add_rpow (⟨a,ha⟩ : NNReal) ⟨b,hb⟩ (le_of_not_ge h)
    have h1 : (a+b)^e≤(2:ℝ)^(e-1)*(a^e+b^e) := by exact_mod_cast h0
    exact h1.trans (mul_le_mul_of_nonneg_right hpow
      (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)))

private theorem perspective_power (p m x : ℝ) (hm : 0<m) :
    m*|x/m|^p=m^(1-p)*|x|^p := by
  rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le,
    Real.rpow_sub hm,Real.rpow_one]
  ring

private theorem perspective_divergence_nonneg {p g m u : ℝ} (hp : 2<p) (hm : 0<m) :
    0≤perspective (divergence p g) m u :=
  mul_nonneg hm.le (divergence_nonneg hp)

theorem heavy_nonneg {p g η v : ℝ} (hp : 2<p) (hη : |η|<1) :
    0≤heavy (divergence p g) η v := by
  have h₁ : 0<1+η := by linarith only [(abs_lt.mp hη).1]
  have h₂ : 0<1-η := by linarith only [(abs_lt.mp hη).2]
  unfold heavy
  exact div_nonneg (add_nonneg (perspective_divergence_nonneg hp h₁)
    (perspective_divergence_nonneg hp h₂)) (by norm_num)

theorem light_power_lower {p g η v l : ℝ} (hp : 2<p) (hη : |η|<1)
    (hl : l≤(2:ℝ)^(2-p)/2) :
    l*(1-|η|)^(1-p)*|v|^p≤heavy (divergence p g) η v := by
  let eps := 1-|η|
  have hε : 0<eps := sub_pos.mpr hη
  have single (x : ℝ) : (2:ℝ)^(2-p)*|x|^p≤divergence p g x := by
    have h := power_bregman (a := g) (b := g+x) hp
    rw [show g+x-g=x by ring] at h
    unfold divergence
    linarith only [h]
  have piece (x : ℝ) : (2:ℝ)^(2-p)*(eps^(1-p)*|x|^p)≤perspective (divergence p g) eps x := by
    have h := mul_le_mul_of_nonneg_left (single (x/eps)) hε.le
    unfold perspective
    have eqn := perspective_power p eps x hε
    nlinarith only [h,congrArg (fun z : ℝ ↦ (2:ℝ)^(2-p)*z) eqn]
  have scale : l*(1-|η|)^(1-p)*|v|^p≤((2:ℝ)^(2-p)*(eps^(1-p)*|v|^p))/2 := by
    change l*eps^(1-p)*|v|^p≤_
    nlinarith only [mul_le_mul_of_nonneg_right hl
      (mul_nonneg (Real.rpow_nonneg hε.le (1-p)) (Real.rpow_nonneg (abs_nonneg v) p))]
  refine scale.trans ?_
  unfold heavy
  rcases le_or_gt 0 η with h | h
  · have hEq : 1-η=eps := by simp [eps,abs_of_nonneg h]
    have alive : 0≤perspective (divergence p g) (1+η) v :=
      perspective_divergence_nonneg hp (by linarith)
    have bound := piece (-v)
    rw [abs_neg] at bound
    rw [hEq]
    linarith only [alive,bound]
  · have hEq : 1+η=eps := by simp [eps,abs_of_neg h]
    have alive : 0≤perspective (divergence p g) (1-η) (-v) :=
      perspective_divergence_nonneg hp (by linarith)
    have bound := piece v
    rw [hEq]
    linarith only [alive,bound]

theorem paired_zero_upper {p g v δ c A : ℝ} (hp : 2<p)
    (hc : 1≤c) (hpow : (2:ℝ)^(p-3)≤c) (hA : (p*(p-1)/2)*c≤A) :
    paired (divergence p g) δ 0 v≤A*(|g|^(p-2)*v^2+|v|^p) := by
  have e : p-2-1=p-3 := by ring
  have h := power_subadd (e := p-2) (a := |g|) (b := |v|) (by linarith) hc
    (by rwa [e]) (abs_nonneg _) (abs_nonneg _)
  have hpos : 0≤p*(p-1)/2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg hpos (sq_nonneg v))
  have vPower : v^2*|v|^(p-2)=|v|^p := by
    rw [← sq_abs,← Real.rpow_two,← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by linarith),
      show (2:ℝ)+(p-2)=p by ring]
  have scalar : (p*(p-1)/2)*v^2*(|g|+|v|)^(p-2)≤A*(|g|^(p-2)*v^2+|v|^p) := by
    have hNonneg := add_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg g) (p-2)) (sq_nonneg v))
      (Real.rpow_nonneg (abs_nonneg v) p)
    have hScale := mul_le_mul_of_nonneg_right hA hNonneg
    nlinarith only [hmul,hScale,congrArg (fun z : ℝ ↦ (p*(p-1)/2)*c*z) vPower]
  have upper := (divergence_upper (b := g) (h := v) hp).trans scalar
  have lower := divergence_upper (b := g) (h := -v) hp
  rw [neg_sq,abs_neg] at lower
  have other := lower.trans scalar
  simp [paired,heavy,perspective]
  linarith only [upper,other]

theorem power_pair_identity {p a d g t : ℝ} (ha : 0<a) (ht : |t|<1) :
    (a*((1+t)/2))^(1-p)*|(g+d)/2|^p+(a*((1-t)/2))^(1-p)*|(g-d)/2|^p=
      a^(1-p)*(|g|^p+heavy (divergence p g) t (d-t*g)) := by
  have hPlus : 0<1+t := by linarith only [(abs_lt.mp ht).1]
  have hMinus : 0<1-t := by linarith only [(abs_lt.mp ht).2]
  have hf (m x : ℝ) (hm : 0<m) :
      (a*(m/2))^(1-p)*|x/2|^p=a^(1-p)*((m/2)*|x/m|^p) := by
    have m2 : 0<m/2 := by positivity
    rw [Real.mul_rpow ha.le m2.le,mul_assoc,← perspective_power p (m/2) (x/2) m2]
    rw [show (x/2)/(m/2)=x/m by field_simp [hm.ne']]
  rw [hf _ _ hPlus,hf _ _ hMinus]
  have e₁ : (g+d)/(1+t)=g+(d-t*g)/(1+t) := by field_simp [hPlus.ne'] <;> ring
  have e₂ : (g-d)/(1-t)=g+(-(d-t*g))/(1-t) := by field_simp [hMinus.ne'] <;> ring
  rw [e₁,e₂]
  unfold heavy perspective divergence
  field_simp [hPlus.ne',hMinus.ne']
  ring


end HlawkaDualTwoLightMoment

end

section

open MeasureTheory Set
open scoped Interval

namespace HlawkaDualHalfHinge

set_option autoImplicit false

noncomputable def hinge (x : ℝ) : ℝ := max 0 x

theorem hinge_hlawka (x y z : ℝ) :
    hinge (x+y)+hinge (x+z)+hinge (y+z)≤hinge x+hinge y+hinge z+hinge (x+y+z) := by
  simp only [hinge,max_def]
  split_ifs <;> linarith

noncomputable def kernel (p m x t : ℝ) : ℝ :=
  (hinge (x-m*t)+hinge (-x-m*t))*(p*(p-1)*t^(p-2))

theorem kernel_hlawka {p m n k x y z t : ℝ} (hp : 2<p) (ht : 0≤t) :
    kernel p (m+n) (x+y) t+kernel p (m+k) (x+z) t+kernel p (n+k) (y+z) t≤
      kernel p m x t+kernel p n y t+kernel p k z t+kernel p (m+n+k) (x+y+z) t := by
  have pos := hinge_hlawka (x-m*t) (y-n*t) (z-k*t)
  have neg := hinge_hlawka (-x-m*t) (-y-n*t) (-z-k*t)
  have weight : 0≤p*(p-1)*t^(p-2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg ht _)
  have h := mul_le_mul_of_nonneg_right (add_le_add pos neg) weight
  rw [show x-m*t+(y-n*t)+(z-k*t)=x+y+z-(m+n+k)*t by ring,
    show -x-m*t+(-y-n*t)+(-z-k*t)=-(x+y+z)-(m+n+k)*t by ring,
    show x-m*t+(y-n*t)=x+y-(m+n)*t by ring,
    show x-m*t+(z-k*t)=x+z-(m+k)*t by ring,
    show y-n*t+(z-k*t)=y+z-(n+k)*t by ring,
    show -x-m*t+(-y-n*t)=-(x+y)-(m+n)*t by ring,
    show -x-m*t+(-z-k*t)=-(x+z)-(m+k)*t by ring,
    show -y-n*t+(-z-k*t)=-(y+z)-(n+k)*t by ring] at h
  unfold kernel
  ring_nf at h ⊢
  linarith only [h]

private theorem continuous_kernel {p : ℝ} (hp : 2<p) (m x : ℝ) : Continuous (kernel p m x) := by
  unfold kernel hinge
  have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
  fun_prop

theorem integral_hinge {p v M : ℝ} (hp : 2≤p) (hv : 0≤v) (hM : v≤M) :
    (∫ t in (0:ℝ)..M, hinge (v-t)*(p*(p-1)*t^(p-2)))=v^p := by
  let F (t : ℝ) := p*v*t^(p-1)-(p-1)*t^p
  let D (t : ℝ) := (v-t)*(p*(p-1)*t^(p-2))
  have hDeriv (t : ℝ) (ht : 0≤t) : HasDerivAt F (D t) t := by
    have d1 := Real.hasDerivAt_rpow_const (x := t) (p := p-1) (Or.inr (by linarith))
    have d2 := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inr (by linarith))
    have d := (d1.const_mul (p*v)).sub (d2.const_mul (p-1))
    rw [show p-1-1=p-2 by ring] at d
    have factor : t^(p-1)=t*t^(p-2) := calc
      _ = t^((1:ℝ)+(p-2)) := by congr 1; ring
      _ = t^(1:ℝ)*t^(p-2) := Real.rpow_add_of_nonneg ht zero_le_one (by linarith)
      _ = _ := by rw [Real.rpow_one]
    rw [factor] at d
    convert d using 1 <;> first | rfl | (dsimp only [D]; ring)
  have hCont : Continuous (fun t : ℝ ↦ hinge (v-t)*(p*(p-1)*t^(p-2))) := by
    unfold hinge
    have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
      continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
    fun_prop
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := D) (a := (0:ℝ)) (b := v)
    (fun t ht ↦ hDeriv t (by rw [uIcc_of_le hv] at ht; exact ht.1)) (by
      unfold D
      have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
        continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
      exact (show Continuous (fun t : ℝ ↦ (v-t)*(p*(p-1)*t^(p-2))) by fun_prop).intervalIntegrable ..)
  have low : (∫ t in (0:ℝ)..v, hinge (v-t)*(p*(p-1)*t^(p-2)))=∫ t in (0:ℝ)..v,D t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hv] at ht
    simp [D,hinge,max_eq_right (sub_nonneg.mpr ht.2)]
  have high : (∫ t in v..M, hinge (v-t)*(p*(p-1)*t^(p-2)))=0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hM] at ht
    simp [hinge,max_eq_left (sub_nonpos.mpr ht.1)]
  have F0 : F 0=0 := by
    simp [F,Real.zero_rpow (by linarith : p-1≠0),Real.zero_rpow (by linarith : p≠0)]
  have Fv : F v=v^p := by
    rcases hv.eq_or_lt with h | h
    · simpa only [← h,Real.zero_rpow (by linarith : p≠0)] using F0
    · have factor : v*v^(p-1)=v^p := calc
        _ = v^(1:ℝ)*v^(p-1) := by rw [Real.rpow_one]
        _ = v^((1:ℝ)+(p-1)) := (Real.rpow_add h _ _).symm
        _ = _ := by congr 1; ring
      unfold F
      rw [mul_assoc,factor]
      ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable 0 v)
    (hCont.intervalIntegrable v M),low,high,hInt,F0,Fv]
  ring

end HlawkaDualHalfHinge

end

section

open Set MeasureTheory HlawkaTwoPlusTwo HlawkaDualTwoLightPower HlawkaDualTwoLightIntegral
open scoped Interval

namespace HlawkaDualPairQuadraticScaled

set_option autoImplicit false

private noncomputable def weight (p s : ℝ) : ℝ := (1-s)*(p*(p-1)*s^(p-2))

private theorem weight_continuous {p : ℝ} (hp : 2≤p) : Continuous (weight p) := by
  unfold weight
  have h : Continuous (fun s : ℝ ↦ s^(p-2)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith only [hp]))
  fun_prop

private theorem weight_integral {p : ℝ} (hp : 2≤p) : (∫ s in (0:ℝ)..1,weight p s)=1 := by
  have h := HlawkaDualHalfHinge.integral_hinge hp (v:=1) (M:=1) (by norm_num) le_rfl
  rw [Real.one_rpow] at h
  calc
    _ = ∫ s in (0:ℝ)..1,HlawkaDualHalfHinge.hinge (1-s)*(p*(p-1)*s^(p-2)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
      simp only [weight,HlawkaDualHalfHinge.hinge,max_eq_right (sub_nonneg.mpr hs.2)]
    _ = 1 := h

private theorem basic_integral : (∫ s in (0:ℝ)..1,1-s)=1/2 := by
  have h := weight_integral (p:=2) (by norm_num)
  unfold weight at h
  rw [sub_self,show (2:ℝ)*(2-1)=2 by norm_num] at h
  simp only [Real.rpow_zero,mul_one] at h
  rw [intervalIntegral.integral_mul_const] at h
  linarith only [h]

theorem remainder_upper_scaled {p b h c : ℝ} (hp : 2<p) (hc : 1≤c)
    (hcPow : (2:ℝ)^(p-3)≤c) :
    divergence p b h≤(p*(p-1)/2)*c*|b|^(p-2)*h^2+c*|h|^p := by
  let C := c*(p*(p-1)*h^2*|b|^(p-2))
  let U := c*|h|^p
  have e₀ : 0≤p-2 := by linarith only [hp]
  have hC : 0≤p*(p-1)*h^2 := mul_nonneg
    (mul_nonneg (by linarith only [hp]) (by linarith only [hp])) (sq_nonneg h)
  have low : Continuous (remainderIntegrand p b h) := by
    unfold remainderIntegrand
    have pow : Continuous (fun t : ℝ ↦ |b+h*t|^(p-2)) :=
      (show Continuous (fun t : ℝ ↦ |b+h*t|) by fun_prop).rpow_const (fun _ ↦ Or.inr e₀)
    fun_prop
  have lower := low.intervalIntegrable (μ:=volume) (0:ℝ) 1
  have c₁ := ((show Continuous (fun s : ℝ ↦ 1-s) by fun_prop).const_mul C).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have c₂ := ((weight_continuous hp.le).const_mul U).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have factor : h^2*|h|^(p-2)=|h|^p := by
    rw [← sq_abs,← Real.rpow_two,← Real.rpow_add_of_nonneg (abs_nonneg h) (by norm_num) e₀,
      show (2:ℝ)+(p-2)=p by ring]
  have bound := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) lower (c₁.add c₂) (fun s hs ↦ by
    have a := abs_add_le b (h*s)
    rw [abs_mul,abs_of_nonneg hs.1] at a
    have bnd := Real.rpow_le_rpow (abs_nonneg _) a e₀
    have split := HlawkaDualTwoLightMoment.power_subadd (e:=p-2) e₀ hc
      (by rwa [show p-2-1=p-3 by ring]) (abs_nonneg b) (mul_nonneg (abs_nonneg h) hs.1)
    rw [Real.mul_rpow (abs_nonneg h) hs.1] at split
    have scaled := mul_le_mul_of_nonneg_left (bnd.trans split) (mul_nonneg (sub_nonneg.mpr hs.2) hC)
    change remainderIntegrand p b h s≤C*(1-s)+U*weight p s
    unfold remainderIntegrand weight
    dsimp only [C,U]
    nlinarith only [scaled,congrArg (fun q : ℝ ↦ (1-s)*c*p*(p-1)*s^(p-2)*q) factor])
  rw [← divergence_integral hp, intervalIntegral.integral_add c₁ c₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,basic_integral,
    weight_integral hp.le] at bound
  dsimp only [C,U] at bound
  nlinarith only [bound]

theorem paired_upper_scaled {p b δ v c : ℝ} (hp : 2<p) (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c) :
    HlawkaDualTwoLight.paired (divergence p b) δ 0 v≤(p*(p-1)/2)*c*|b|^(p-2)*v^2+c*|v|^p := by
  have upper := remainder_upper_scaled (b:=b) (h:=v) hp hc hcPow
  have lower := remainder_upper_scaled (b:=b) (h:=-v) hp hc hcPow
  rw [abs_neg,neg_sq] at lower
  simp [HlawkaDualTwoLight.paired,HlawkaDualTwoLight.heavy,HlawkaDualTwoLight.perspective]
  linarith only [upper,lower]


end HlawkaDualPairQuadraticScaled

end

section
namespace HlawkaDualRayFeatures
theorem positive_power_tangent {p a c : ℝ} (hp : 1<p) (ha : 0≤a) (hc : 0≤c) :
    c^p + (p*c^(p-1))*(a-c) ≤ a^p := by
  by_cases hzero : c=0
  · have hp₀ : 0<p := zero_lt_one.trans hp
    have hp₁ : 0<p-1 := sub_pos.mpr hp
    rw [hzero,Real.zero_rpow hp₀.ne',Real.zero_rpow hp₁.ne']
    simpa only [mul_zero,zero_mul,add_zero] using Real.rpow_nonneg ha p
  have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm hzero)
  have conv := convexOn_rpow hp.le
  have deriv : HasDerivAt (fun t : ℝ ↦ t^p) (p*c^(p-1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc'.ne')
  rcases lt_trichotomy c a with h | h | h
  · have secant := conv.le_slope_of_hasDerivAt hc ha h deriv
    rw [slope_def_field] at secant
    have line := (le_div_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [line]
  · subst a
    simp
  · have secant := conv.slope_le_of_hasDerivAt ha hc h deriv
    rw [slope_def_field] at secant
    have line := (div_le_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [line]


end HlawkaDualRayFeatures

end

section
open HlawkaDualTwoLightPower HlawkaTwoPlusTwo
namespace HlawkaDualTwoLightActivation055
private theorem square_power (x t : ℝ) : (x^2)^t = |x|^(2*t) := by
  rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg x)]

theorem signedPower_factor {r x : ℝ} (hr : 1 < r) :
    signedPower r x = x * |x|^(r-1) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [signedPower_of_nonpos (by linarith) hx.le, abs_of_neg hx,
      show (-x)^r = (-x)^(1:ℝ)*(-x)^(r-1) by
        rw [← Real.rpow_add (neg_pos.mpr hx), show 1+(r-1)=r by ring], Real.rpow_one]
    ring
  · simp [hx, signedPower, Real.zero_rpow (by linarith : r ≠ 0)]
  · rw [signedPower, if_pos hx.le, abs_of_pos hx,
      show x^r=x^(1:ℝ)*x^(r-1) by rw [← Real.rpow_add hx, show 1+(r-1)=r by ring],
      Real.rpow_one]

/-- The tangent to the square-power function gives the sharp quadratic term. -/
theorem divergence_sharp_quadratic {p b h : ℝ} (hp : 2 < p) :
    (p/2)*|b|^(p-2)*h^2 ≤ divergence p b h := by
  have tangent := HlawkaDualRayFeatures.positive_power_tangent
    (p := p/2) (a := (b+h)^2) (c := b^2) (by linarith) (sq_nonneg _) (sq_nonneg _)
  simp only [square_power] at tangent
  rw [show 2*(p/2)=p by ring, show 2*(p/2-1)=p-2 by ring] at tangent
  rw [divergence, signedPower_factor (show 1<p-1 by linarith), show p-1-1=p-2 by ring]
  ring_nf at tangent ⊢
  linarith only [tangent]


end HlawkaDualTwoLightActivation055

end

section

open Set HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualInterpolation HlawkaTwoPlusTwo

namespace HlawkaDualTwoLightJointPower

set_option autoImplicit false

noncomputable def joint (p r b : ℝ) : ℝ :=
  (|b+1|^p+|b-r|^p/r-(1+1/r)*|b|^p)/2

theorem joint_divergence {p r b : ℝ} (hr : 0<r) :
    joint p r b=(divergence p b 1+divergence p b (-r)/r)/2 := by
  unfold joint divergence
  rw [show b + -r=b-r by ring]
  field_simp [hr.ne'] <;> ring

theorem joint_mono {p r s b : ℝ} (hp : 2<p) (hr : 0<r) (hrs : r≤s) :
    joint p r b≤joint p s b := by
  have hs : 0<s := hr.trans_le hrs
  let t := r/s
  have ht : 0≤t := div_nonneg hr.le hs.le
  have ht₁ : t≤1 := (div_le_one hs).2 hrs
  have cv := (divergence_convex (g:=b) hp).2 (mem_univ (0:ℝ)) (mem_univ (-s))
    (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul,mul_zero,zero_add,show divergence p b 0=0 by simp [divergence]] at cv
  have hArg : t*(-s)=-r := by dsimp [t]; field_simp [hs.ne']
  rw [hArg] at cv
  have secant : divergence p b (-r)/r≤divergence p b (-s)/s := by
    apply (div_le_div_iff₀ hr hs).2
    have z := mul_le_mul_of_nonneg_right cv hs.le
    have eq : t*divergence p b (-s)*s=divergence p b (-s)*r := by
      dsimp [t]
      field_simp [hs.ne'] <;> ring
    rwa [eq] at z
  rw [joint_divergence hr,joint_divergence hs]
  linarith only [secant]

private theorem line_deriv {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ |b+h*x|^p) (p*h*signedPower (p-1) (b+h*t)) t := by
  have hFun : powPerspective p 1 0 b h = (fun x : ℝ ↦ |b+h*x|^p) := by
    funext x
    simp [powPerspective]
  have d := powPerspective_hasDerivAt p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa [powPerspectiveDeriv] using d

private theorem line_deriv2 {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) (p*(p-1)*h^2*|b+h*t|^(p-2)) t := by
  have hFun : powPerspectiveDeriv p 1 0 b h = (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) := by
    funext x
    simp [powPerspectiveDeriv]
  have d := powPerspective_hasDerivAt2 p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa using d

theorem aligned_quadratic {p b h : ℝ} (hp : 2<p) (same : 0≤b*h) :
    (p*(p-1)/2)*|b|^(p-2)*h^2≤divergence p b h := by
  let C := p*(p-1)*h^2*|b|^(p-2)
  have bound (x : ℝ) (hx : x∈interior (Icc (0:ℝ) 1)) :
      -(p*(p-1)*h^2*|b+h*x|^(p-2))≤-C := by
    have x₀ := (interior_subset hx).1
    have grow : |b|≤|b+h*x| := by
      apply sq_le_sq.mp
      nlinarith only [mul_nonneg same x₀,sq_nonneg (h*x)]
    have monotone := Real.rpow_le_rpow (abs_nonneg _) grow (show 0≤p-2 by linarith only [hp])
    have c : 0≤p*(p-1)*h^2 := mul_nonneg (mul_nonneg (by linarith only [hp])
      (by linarith only [hp])) (sq_nonneg h)
    exact neg_le_neg (mul_le_mul_of_nonneg_left monotone c)
  have taylor := upper_taylor_of_second_derivative (s:=1) (M:=-C) zero_le_one
    (fun _ _ ↦ ((line_deriv (p:=p) (b:=b) (h:=h) hp).neg).continuousAt.continuousWithinAt)
    (line_deriv (p:=p) (b:=b) (h:=h) hp).neg
    (fun x _ ↦ (line_deriv (t:=x) hp).neg.hasDerivWithinAt)
    (fun x _ ↦ (line_deriv2 (t:=x) hp).neg.hasDerivWithinAt) bound
  simp only [mul_one,mul_zero,add_zero,one_pow,one_mul] at taylor
  unfold divergence
  dsimp [C] at taylor
  simp only [mul_one,mul_zero,add_zero,one_pow,one_mul] at taylor
  linarith only [taylor,show p*h*signedPower (p-1) b=p*signedPower (p-1) b*h by ring,
    show p*(p-1)*h^2*|b|^(p-2)/2=(p*(p-1)/2)*|b|^(p-2)*h^2 by ring]

theorem of_compact {p r L : ℝ} (hp : 2<p) (hr : 0<r)
    (hneg : L≤p/4) (hpos : L≤(p*(p-1)/4)*r^(p-2))
    (hCore : ∀ b∈Icc (-1:ℝ) r, L≤joint p r b) (b : ℝ) : L≤joint p r b := by
  by_cases lower : -1≤b
  · by_cases upper : b≤r
    · exact hCore b ⟨lower,upper⟩
    · have b₀ : 0≤b := hr.le.trans (le_of_not_ge upper)
      have power := Real.rpow_le_rpow hr.le (show r≤|b| by rw [abs_of_nonneg b₀]; exact le_of_not_ge upper)
        (show 0≤p-2 by linarith only [hp])
      have lower := aligned_quadratic (p:=p) (b:=b) (h:=1) hp (by simpa using b₀)
      have second := div_nonneg (divergence_nonneg (p:=p) (b:=b) (h:=-r) hp) hr.le
      have c : 0≤p*(p-1)/2 := div_nonneg (mul_nonneg (by linarith only [hp])
        (by linarith only [hp])) (by norm_num)
      have raised := mul_le_mul_of_nonneg_left power c
      rw [joint_divergence hr]
      norm_num at lower
      linarith only [lower,second,raised,hpos]
  · have abs_b : 1≤|b| := by rw [abs_of_nonpos (by linarith only [lt_of_not_ge lower])]; linarith only [lt_of_not_ge lower]
    have power := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) abs_b (show 0≤p-2 by linarith only [hp])
    rw [Real.one_rpow] at power
    have lower := HlawkaDualTwoLightActivation055.divergence_sharp_quadratic (p:=p) (b:=b) (h:=1) hp
    have second := div_nonneg (divergence_nonneg (p:=p) (b:=b) (h:=-r) hp) hr.le
    have raised := mul_le_mul_of_nonneg_left power (show 0≤p/2 by linarith only [hp])
    rw [joint_divergence hr]
    norm_num at lower raised
    linarith only [lower,second,raised,hneg]

private theorem scale {p r b v : ℝ} (hr : 0<r) (hv : v≠0) :
    (divergence p b v+divergence p b (-(r*v))/r)/2=|v|^p*joint p r (b/v) := by
  have bind₀ : b=v*(b/v) := by field_simp [hv]
  have bind₁ : b+v=v*(b/v+1) := by rw [mul_add,mul_one,←bind₀]
  have bind₂ : b+ -(r*v)=v*(b/v-r) := by rw [mul_sub,←bind₀]; ring
  have ap (x : ℝ) : |v*x|^p=|v|^p*|x|^p := by
    rw [abs_mul,Real.mul_rpow (abs_nonneg v) (abs_nonneg x)]
  unfold joint divergence
  rw [bind₁,bind₂,ap,ap,show |b|^p=|v|^p*|b/v|^p by rw [←ap,←bind₀]]
  field_simp [hr.ne'] <;> ring

private theorem heavy_pair {η V : ℝ} (F : ℝ→ℝ) (hη : |η|<1) :
    let ε := 1-|η|
    let r := ε/(1+|η|)
    ∃ v : ℝ, |v|=|V|/ε ∧ heavy F η V=ε*((F v+F (-(r*v))/r)/2) := by
  let ε := 1-|η|
  let M := 1+|η|
  let r := ε/M
  have e₀ : 0<ε := sub_pos.mpr hη
  have m₀ : 0<M := by dsimp [M]; positivity
  have r₀ : 0<r := div_pos e₀ m₀
  have ratio : ε/r=M := by dsimp [r]; field_simp [e₀.ne',m₀.ne']
  rcases le_or_gt 0 η with nonneg|neg
  · have part : ε=1-η := by simp [ε,abs_of_nonneg nonneg]
    have large : M=1+η := by simp [M,abs_of_nonneg nonneg]
    refine ⟨-V/ε,by rw [abs_div,abs_neg,abs_of_pos e₀],?_⟩
    have value : -(r*(-V/ε))=V/M := by dsimp [r]; field_simp [e₀.ne',m₀.ne'] <;> ring
    rw [value]
    calc
      _ = (M*F (V/M)+ε*F (-V/ε))/2 := by rw [heavy,perspective,perspective,part,large]
      _ = _ := by rw [←ratio]; ring
  · have part : ε=1+η := by rw [show ε=1-|η| from rfl,abs_of_neg neg]; ring
    have large : M=1-η := by rw [show M=1+|η| from rfl,abs_of_neg neg]; ring
    refine ⟨V/ε,by rw [abs_div,abs_of_pos e₀],?_⟩
    have value : -(r*(V/ε))= -V/M := by dsimp [r]; field_simp [e₀.ne',m₀.ne'] <;> ring
    rw [value]
    calc
      _ = (ε*F (V/ε)+M*F (-V/M))/2 := by rw [heavy,perspective,perspective,part,large]
      _ = _ := by rw [←ratio]; ring

theorem heavy_power {p r L b η V : ℝ} (hp : 2<p) (hr : 0<r) (hη : |η|<1)
    (hRatio : r≤(1-|η|)/(1+|η|)) (bound : ∀ x : ℝ, L≤joint p r x) :
    L*(1-|η|)^(1-p)*|V|^p≤heavy (divergence p b) η V := by
  let ε := 1-|η|
  let rr := ε/(1+|η|)
  have e₀ : 0<ε := sub_pos.mpr hη
  have rr₀ : 0<rr := hr.trans_le hRatio
  obtain ⟨v,vAbs,hHeavy⟩ := heavy_pair (V:=V) (divergence p b) hη
  change |v|=|V|/ε at vAbs
  change _=ε*((divergence p b v+divergence p b (-(rr*v))/rr)/2) at hHeavy
  change L*ε^(1-p)*|V|^p≤_
  by_cases v₀ : v=0
  · have V₀ : V=0 := by
      rw [v₀,abs_zero] at vAbs
      rcases (div_eq_zero_iff.mp vAbs.symm) with z | z
      · exact abs_eq_zero.mp z
      · exact (e₀.ne' z).elim
    rw [hHeavy,v₀,V₀]
    simp [divergence,Real.zero_rpow (show p≠0 by linarith only [hp])]
  have exactPower : ε*|v|^p=ε^(1-p)*|V|^p := by
    rw [vAbs,Real.div_rpow (abs_nonneg _) e₀.le,Real.rpow_sub e₀,Real.rpow_one]
    ring
  rw [hHeavy,scale rr₀ v₀,mul_assoc L,←exactPower]
  have core := (bound (b/v)).trans (joint_mono (b:=b/v) hp hr hRatio)
  have z := mul_le_mul_of_nonneg_left core (mul_nonneg e₀.le (Real.rpow_nonneg (abs_nonneg v) p))
  linarith only [z,show L*(ε*|v|^p)=(ε*|v|^p)*L by ring,
    show ε*(|v|^p*joint p rr (b/v))=(ε*|v|^p)*joint p rr (b/v) by ring]

private theorem pair_quadratic {p r b v : ℝ} (hp : 2<p) (hr : 0<r) (hr₁ : r≤1) :
    (p/4)*(1+(p-1)*r)*|b|^(p-2)*v^2≤(divergence p b v+divergence p b (-(r*v))/r)/2 := by
  let D := (p/2)*|b|^(p-2)*v^2
  have D₀ : 0≤D := mul_nonneg (mul_nonneg (by linarith only [hp])
    (Real.rpow_nonneg (abs_nonneg _) _)) (sq_nonneg _)
  have first := HlawkaDualTwoLightActivation055.divergence_sharp_quadratic (p:=p) (b:=b) (h:=v) hp
  have second := HlawkaDualTwoLightActivation055.divergence_sharp_quadratic (p:=p) (b:=b) (h:=-(r*v)) hp
  change D≤_ at first
  have s : r*D≤divergence p b (-(r*v))/r := by
    apply (le_div_iff₀ hr).2
    dsimp [D]
    nlinarith only [second]
  have repr : (p/4)*(1+(p-1)*r)*|b|^(p-2)*v^2=(1+(p-1)*r)*D/2 := by dsimp [D]; ring
  rw [repr]
  by_cases sign : 0≤b*v
  · have align := aligned_quadratic (p:=p) (b:=b) (h:=v) hp sign
    have big : (p-1)*D≤divergence p b v := by dsimp [D]; nlinarith only [align]
    have order : 1+(p-1)*r≤p-1+r := by nlinarith only [mul_nonneg (show 0≤p-2 by linarith only [hp]) (sub_nonneg.mpr hr₁)]
    have paid := mul_le_mul_of_nonneg_right order D₀
    nlinarith only [paid,big,s]
  · have sign' : 0≤b * -(r*v) := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_ge sign)]
    have aligned := aligned_quadratic hp sign'
    have big : (p-1)*r*D≤divergence p b (-(r*v))/r := by
      apply (le_div_iff₀ hr).2
      dsimp [D]
      nlinarith only [aligned]
    nlinarith only [big,first]

theorem heavy_quadratic {p r J b η V : ℝ} (hp : 2<p) (hη : |η|<1)
    (hRatio : r≤(1-|η|)/(1+|η|)) (hJ : J≤1+(p-1)*r) :
    let ε := 1-|η|
    (p/4)*J*ε*|b|^(p-2)*(V/ε)^2≤heavy (divergence p b) η V := by
  let ε := 1-|η|
  let rr := ε/(1+|η|)
  have e₀ : 0<ε := sub_pos.mpr hη
  have m₀ : 0<1+|η| := by positivity
  have r₀ : 0<rr := div_pos e₀ m₀
  have r₁ : rr≤1 := (div_le_one m₀).2 (by dsimp [ε]; linarith only [abs_nonneg η])
  obtain ⟨v,vAbs,hHeavy⟩ := heavy_pair (V:=V) (divergence p b) hη
  change _=ε*((divergence p b v+divergence p b (-(rr*v))/rr)/2) at hHeavy
  have paired := pair_quadratic (p:=p) (r:=rr) (b:=b) (v:=v) hp r₀ r₁
  have cubic : J≤1+(p-1)*rr := hJ.trans (by
    have c := mul_le_mul_of_nonneg_left hRatio (show 0≤p-1 by linarith only [hp])
    linarith only [c])
  have factor : 0≤(p/4)*|b|^(p-2)*v^2 := mul_nonneg (mul_nonneg
    (by linarith only [hp]) (Real.rpow_nonneg (abs_nonneg _) _)) (sq_nonneg _)
  have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cubic factor) e₀.le
  have w := mul_le_mul_of_nonneg_left paired e₀.le
  have v2 : v^2=(V/ε)^2 := by
    change |v|=|V|/ε at vAbs
    have absV : |V/ε|=|V|/ε := by rw [abs_div,abs_of_pos e₀]
    rw [←sq_abs v,vAbs,←absV,sq_abs]
  change (p/4)*J*ε*|b|^(p-2)*(V/ε)^2≤_
  rw [v2] at d w
  calc
    _ = ε*(J*((p/4)*|b|^(p-2)*(V/ε)^2)) := by ring
    _ ≤ ε*((1+(p-1)*rr)*((p/4)*|b|^(p-2)*(V/ε)^2)) := d
    _ = ε*((p/4)*(1+(p-1)*rr)*|b|^(p-2)*(V/ε)^2) := by ring
    _ ≤ _ := w
    _ = _ := hHeavy.symm


end HlawkaDualTwoLightJointPower

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment

namespace HlawkaDualTwoLightPositiveCap

set_option autoImplicit false

private theorem scale_maximum {p A B X v : ℝ} (hp : 2<p) (hA : 0<A) (hB : 0<B) :
    A*(|X|^(p-2)*v^2)-B*|v|^p≤((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))*|X|^p := by
  by_cases hX0 : X=0
  · subst X
    simp only [abs_zero,Real.zero_rpow (by linarith : p-2≠0),Real.zero_rpow (by linarith : p≠0),
      zero_mul,mul_zero,zero_sub,neg_nonpos]
    exact mul_nonneg hB.le (Real.rpow_nonneg (abs_nonneg _) _)
  let t := |v|/|X|
  have hX := abs_pos.mpr hX0
  have ht : 0≤t := div_nonneg (abs_nonneg _) hX.le
  have ht' : |v|= |X| * t := by dsimp [t]; field_simp [hX.ne']
  have tv : v^2= |X|^2*t^2 := by rw [← sq_abs,ht',mul_pow]
  have tp : |v|^p= |X|^p*t^p := by rw [ht',Real.mul_rpow hX.le ht]
  have Xp : |X|^(p-2)*|X|^2= |X|^p := by
    rw [← Real.rpow_two,← Real.rpow_add hX,show p-2+(2:ℝ)=p by ring]
  have max := maximum_quadratic_minus_power hp hA hB ht
  calc
    _ = |X|^p*(A*t^2-B*t^p) := by
      rw [tv,tp,show |X|^(p-2)*(|X|^2*t^2)=|X|^p*t^2 by rw [← mul_assoc,Xp]]
      ring
    _ ≤ |X|^p*((1-2/p)*A*(2*A/(p*B))^(2/(p-2))) :=
      mul_le_mul_of_nonneg_left max (Real.rpow_nonneg hX.le _)
    _ = _ := by ring

theorem scaled_quadratic_minus_power {p A B X v : ℝ} (hp : 2<p) (hA : 0<A) (hB : 0<B) :
    A*(|X|^(p-2)*v^2)-B*|v|^p≤((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))*|X|^p :=
  scale_maximum hp hA hB


end HlawkaDualTwoLightPositiveCap

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment HlawkaDualTwoLightJointPower

namespace HlawkaDualTwoLightJointPositive

set_option autoImplicit false

theorem positive_cap_comparison_light_mass {p W s δ η γ A B l c r X G Y : ℝ}
    (hp : 2<p) (hW : 0<W) (hs : 0<s) (hδ : |δ|<1) (hη : |η|<1)
    (hγ : 0≤γ) (hA : 0<A) (hB : 0<B) (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c)
    (hCurv : (p*(p-1)/2)*c≤A) (hr : 0<r) (hRatio : r≤(1-|η|)/(1+|η|))
    (hBound : ∀ b : ℝ, l≤joint p r b) (hLight : c+B≤l*(s/W)^(1-p))
    (hReserve : (1-|η|)*((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))≤1-((W+γ)/W)^(1-p)) :
    (W+γ)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X))≤
      W^(1-p)*(|X|^p+heavy (divergence p X) δ (G-δ*X))+
      s^(1-p)*heavy (divergence p (-G)) η (Y+η*G) := by
  let ρ := s/W
  let L := (W+γ)/W
  let ε := 1-|η|
  let V := Y+η*G
  let v := V/ε
  let H := heavy (divergence p X) δ (G-δ*X)
  let R := heavy (divergence p (-G)) η V
  let T := paired (divergence p X) δ η (Y+η*δ*X)
  let P := paired (divergence p X) δ 0 v
  have hρ : 0<ρ := div_pos hs hW
  have hL₁ : 1≤L := (le_div_iff₀ hW).2 (by linarith)
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have hE : 0<ε := sub_pos.mpr hη
  have hH : 0≤H := heavy_nonneg hp hδ
  have hδ' : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ
  have hT : 0≤T := heavy_nonneg hp hδ'
  have hC : L^(1-p)≤1 := by
    have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hL₁ (by linarith : 1-p≤0)
    simpa only [Real.one_rpow] using h
  have hPR : T≤ |η| * H+ε*P := by
    have h := paired_perturb (F := divergence p X) (divergence_convex hp) hδ hη
      (u := G-δ*X) (v := V)
    rw [show V-η*(G-δ*X)=Y+η*δ*X by dsimp only [V]; ring] at h
    exact h
  have hV : V=ε*v := by dsimp [v]; field_simp [hE.ne']
  have ePow : ε^(1-p)*|V|^p=ε*|v|^p := by
    rw [hV,abs_mul,abs_of_pos hE,Real.mul_rpow hE.le (abs_nonneg _),
      ← mul_assoc,← Real.rpow_add hE,show 1-p+p=1 by ring,Real.rpow_one]
  have light : l*(ε*|v|^p)≤R := by
    have h := heavy_power (b := -G) (V := V) hp hr hη hRatio hBound
    change l*ε^(1-p)*|V|^p≤R at h
    rw [mul_assoc,ePow] at h
    exact h
  have lightScaled := mul_le_mul_of_nonneg_left light (Real.rpow_nonneg hρ.le (1-p))
  have hN := mul_nonneg hE.le (Real.rpow_nonneg (abs_nonneg v) p)
  have rawPair := HlawkaDualPairQuadraticScaled.paired_upper_scaled (δ:=δ) (b:=X) (v:=v) hp hc hcPow
  have quadratic := mul_le_mul_of_nonneg_right hCurv
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg X) (p-2)) (sq_nonneg v))
  have pair : P≤A*(|X|^(p-2)*v^2)+c*|v|^p := by
    dsimp only [P]
    nlinarith only [rawPair,quadratic]
  have pairScaled := mul_le_mul_of_nonneg_left pair hE.le
  have loss := mul_le_mul_of_nonneg_left
    (HlawkaDualTwoLightPositiveCap.scaled_quadratic_minus_power (X:=X) (v:=v) hp hA hB) hE.le
  have reserve := mul_le_mul_of_nonneg_right hReserve (Real.rpow_nonneg (abs_nonneg X) p)
  have hloss : ε*P≤ρ^(1-p)*R+(1-L^(1-p))*|X|^p := by
    have h := mul_le_mul_of_nonneg_right hLight hN
    change ε*P≤_
    change ε*P≤ε*(A*(|X|^(p-2)*v^2)+c*|v|^p) at pairScaled
    nlinarith only [h,lightScaled,pairScaled,loss,reserve]
  have hScaledEta := mul_le_of_le_one_left hH hη.le
  have hScaledPair := mul_le_of_le_one_left hT hC
  have normalized : L^(1-p)*(|X|^p+T)≤|X|^p+H+ρ^(1-p)*R := by
    nlinarith only [hloss,hPR,hScaledEta,hScaledPair]
  have hMain := mul_le_mul_of_nonneg_left normalized (Real.rpow_nonneg hW.le (1-p))
  have eq₁ : W^(1-p)*L^(1-p)=(W+γ)^(1-p) := by
    rw [← Real.mul_rpow hW.le hL.le,show W*L=W+γ by dsimp [L]; field_simp [hW.ne']]
  have eq₂ : W^(1-p)*ρ^(1-p)=s^(1-p) := by
    rw [← Real.mul_rpow hW.le hρ.le,show W*ρ=s by dsimp [ρ]; field_simp [hW.ne']]
  calc
    _ = W^(1-p)*(L^(1-p)*(|X|^p+T)) := by rw [← mul_assoc,eq₁]
    _ ≤ W^(1-p)*(|X|^p+H+ρ^(1-p)*R) := hMain
    _ = _ := by rw [mul_add,← mul_assoc,eq₂]

theorem positive_cap_budget_light_mass {p w₀ w₁ w₂ w₃ γ A B l c r : ℝ}
    (hp : 2<p) (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hγ : 0≤γ) (hA : 0<A) (hB : 0<B)
    (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c) (hCurv : (p*(p-1)/2)*c≤A)
    (hr : 0<r) (hRatio : let η := (w₂-w₃)/(w₂+w₃); r≤(1-|η|)/(1+|η|))
    (hBound : ∀ b : ℝ, l≤joint p r b) (hLight : c+B≤l*((w₂+w₃)/(w₀+w₁))^(1-p))
    (hReserve : let η := (w₂-w₃)/(w₂+w₃);
      (1-|η|)*((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))≤1-((w₀+w₁+γ)/(w₀+w₁))^(1-p)) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1+γ ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  let s := w₂+w₃
  let W := w₀+w₁
  let δ := (w₀-w₁)/W
  let η := (w₂-w₃)/s
  let a₂ := (W+γ)*((1-η*δ)/2)
  let a₃ := (W+γ)*((1+η*δ)/2)
  have hs : 0<s := add_pos hw₂ hw₃
  have hW : 0<W := add_pos hw₀ hw₁
  have hj (x y : ℝ) (hx : 0<x) (hy : 0<y) : |(x-y)/(x+y)|<1 := by
    have hxy := add_pos hx hy
    rw [abs_div,abs_of_pos hxy,div_lt_iff₀ hxy,one_mul,abs_lt]
    exact ⟨by linarith only [hx],by linarith only [hy]⟩
  have hδ : |δ|<1 := hj w₀ w₁ hw₀ hw₁
  have hη : |η|<1 := hj w₂ w₃ hw₂ hw₃
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ
  have hWγ : 0<W+γ := add_pos_of_pos_of_nonneg hW hγ
  have hA₂ : 0<a₂ := mul_pos hWγ (by
    have h := (abs_lt.mp hPair).1
    have p : 0<1-η*δ := by nlinarith only [h]
    exact div_pos p (by norm_num))
  have hA₃ : 0<a₃ := mul_pos hWγ (by
    have h := (abs_lt.mp hPair).2
    have p : 0<1+η*δ := by nlinarith only [h]
    exact div_pos p (by norm_num))
  have hSumA : s+a₂+a₃=1+γ := by
    dsimp only [a₂,a₃,W,s]
    nlinarith only [hMass]
  refine ⟨s,a₂,a₃,hs,hA₂,hA₃,hSumA,?_⟩
  intro f₀ f₁ f₂ f₃ hSum
  let X := f₀-f₁
  let G := f₀+f₁
  let Y := f₂-f₃
  have rows₀ := power_pair_identity (g := X) (d := G) (p := p) hW hδ
  rw [show W*((1+δ)/2)=w₀ by dsimp [δ]; field_simp [hW.ne']; dsimp [W]; ring,
    show W*((1-δ)/2)=w₁ by dsimp [δ]; field_simp [hW.ne']; dsimp [W]; ring,
    show (X+G)/2=f₀ by dsimp [X,G]; ring,
    show (X-G)/2=-f₁ by dsimp [X,G]; ring,abs_neg] at rows₀
  have rows₁ := power_pair_identity (g := -G) (d := Y) (p := p) hs hη
  rw [show s*((1+η)/2)=w₂ by dsimp [η]; field_simp [hs.ne']; dsimp [s]; ring,
    show s*((1-η)/2)=w₃ by dsimp [η]; field_simp [hs.ne']; dsimp [s]; ring,
    show (-G+Y)/2=f₂ by dsimp [G,Y]; linarith only [hSum],
    show (-G-Y)/2=f₃ by dsimp [G,Y]; linarith only [hSum],abs_neg,
    show Y-η*(-G)=Y+η*G by ring] at rows₁
  have pairs := power_pair_identity (g := X) (d := Y) (p := p) hWγ hPair
  have pairEq : a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p=
      (W+γ)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X)) := by
    rw [show (X+Y)/2=f₀+f₂ by dsimp [X,Y]; linarith only [hSum],
      show (X-Y)/2=f₀+f₃ by dsimp [X,Y]; linarith only [hSum],
      show Y-(-η*δ)*X=Y+η*δ*X by ring] at pairs
    simpa only [a₂,a₃,paired,neg_mul,← sub_eq_add_neg,sub_neg_eq_add] using pairs
  have h := positive_cap_comparison_light_mass (δ := δ) (η := η) (X := X) (G := G) (Y := Y)
    hp hW hs hδ hη hγ hA hB hc hcPow hCurv hr hRatio hBound hLight hReserve
  change s^(1-p)*|G|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤_
  nlinarith only [h,rows₀,rows₁,pairEq]

private theorem loss_nonneg {p A B : ℝ} (hp : 2<p) (hA : 0<A) (hB : 0<B) :
    0≤(1-2/p)*A*(2*A/(p*B))^(2/(p-2)) := by
  have pp : 0<p := by linarith only [hp]
  have factor : 0≤1-2/p := sub_nonneg.mpr ((div_le_one pp).2 hp.le)
  exact mul_nonneg (mul_nonneg factor hA.le) (Real.rpow_nonneg (by positivity) _)

theorem positive_cap_comparison {p W s δ η γ A B l c r X G Y : ℝ}
    (hp : 2<p) (hW : 0<W) (hs : 0<s) (hδ : |δ|<1) (hη : |η|<1)
    (hγ : 0≤γ) (hA : 0<A) (hB : 0<B) (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c)
    (hCurv : (p*(p-1)/2)*c≤A) (hr : 0<r) (hRatio : r≤(1-|η|)/(1+|η|))
    (hBound : ∀ b : ℝ, l≤joint p r b) (hLight : c+B≤l*(s/W)^(1-p))
    (hReserve : (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤1-((W+γ)/W)^(1-p)) :
    (W+γ)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X))≤
      W^(1-p)*(|X|^p+heavy (divergence p X) δ (G-δ*X))+
      s^(1-p)*heavy (divergence p (-G)) η (Y+η*G) := by
  exact positive_cap_comparison_light_mass hp hW hs hδ hη hγ hA hB hc hcPow hCurv hr hRatio hBound hLight
    ((mul_le_of_le_one_left (loss_nonneg hp hA hB) (by linarith only [abs_nonneg η])).trans hReserve)

theorem positive_cap_budget {p w₀ w₁ w₂ w₃ γ A B l c r : ℝ}
    (hp : 2<p) (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hγ : 0≤γ) (hA : 0<A) (hB : 0<B)
    (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c) (hCurv : (p*(p-1)/2)*c≤A)
    (hr : 0<r) (hRatio : let η := (w₂-w₃)/(w₂+w₃); r≤(1-|η|)/(1+|η|))
    (hBound : ∀ b : ℝ, l≤joint p r b) (hLight : c+B≤l*((w₂+w₃)/(w₀+w₁))^(1-p))
    (hReserve : (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤1-((w₀+w₁+γ)/(w₀+w₁))^(1-p)) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1+γ ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  apply positive_cap_budget_light_mass hp hw₀ hw₁ hw₂ hw₃ hMass hγ hA hB hc hcPow hCurv hr hRatio hBound hLight
  dsimp only
  exact (mul_le_of_le_one_left (loss_nonneg hp hA hB) (by linarith only [abs_nonneg ((w₂-w₃)/(w₂+w₃))])).trans hReserve


end HlawkaDualTwoLightJointPositive

end

section

open HlawkaDualInterpolation

namespace HlawkaDualTwoLightReserve

set_option autoImplicit false

theorem one_sub_negative_power_bracket {a x : ℝ} (ha : 0≤a) (hx : 0≤x) :
    a*x*(1-(a+1)*x)≤1-(1+x)^(-a) ∧ 1-(1+x)^(-a)≤a*x := by
  have top : 0<1+x := by linarith
  have h0 := negative_power_tangent (r := -a) (x := 1+x) (c := 1)
    (neg_nonpos.mpr ha) top zero_lt_one
  have h1 := negative_power_tangent (r := -a) (x := 1) (c := 1+x)
    (neg_nonpos.mpr ha) zero_lt_one top
  have h2 := negative_power_tangent (r := -a-1) (x := 1+x) (c := 1)
    (by linarith) top zero_lt_one
  simp only [Real.one_rpow,mul_one,add_sub_cancel_left] at h0 h1 h2
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg ha hx)
  exact ⟨by nlinarith only [h1,h3], by linarith only [h0]⟩


end HlawkaDualTwoLightReserve

end

section

/- Cyclic ratio bounds retain the Apache-2.0 attribution to Ezzeri Esa. -/
namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

end

section

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 3000000

def signCenters {E : Type*} [AddCommGroup E] (a b c : E) : Fin 4 → E :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

def ScalarBudget (q : ℝ) (w : Fin 4 → ℝ) (k : ℝ) : Prop :=
  ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ k ∧
    ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
      (∑ i, w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)) ≤
        ∑ j, α j*moment q (x j)

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable def dualGradient (q x : ℝ) : ℝ :=
  (max x 0)^(q-1)-(max (-x) 0)^(q-1)

private theorem dualGradient_of_nonneg {q x : ℝ} (hq : 1 < q) (hx : 0 ≤ x) :
    dualGradient q x = x^(q-1) := by
  simp [dualGradient,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem dualGradient_of_nonpos {q x : ℝ} (hq : 1 < q) (hx : x ≤ 0) :
    dualGradient q x = -(-x)^(q-1) := by
  simp [dualGradient,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem continuous_dualGradient {q : ℝ} (hq : 1 < q) :
    Continuous (dualGradient q) := by
  unfold dualGradient
  exact ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (sub_pos.mpr hq).le)).sub
    ((continuous_id.neg.max continuous_const).rpow_const
      (fun _ => Or.inr (sub_pos.mpr hq).le))

private theorem dualGradient_mul {q x : ℝ} (hq : 1 < q) :
    dualGradient q x*x = moment q x := by
  have he : q-1+1 ≠ 0 := by linarith only [hq]
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx, moment,abs_of_nonneg hx,
      ← Real.rpow_add_one' hx he,sub_add_cancel]
  · rw [dualGradient_of_nonpos hq hx.le, moment,abs_of_neg hx]
    calc
      _ = (-x)^(q-1)*(-x) := by ring
      _ = _ := by rw [← Real.rpow_add_one' (neg_nonneg.mpr hx.le) he,sub_add_cancel]

private theorem abs_dualGradient {q x : ℝ} (hq : 1 < q) :
    |dualGradient q x| = |x|^(q-1) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx,abs_of_nonneg hx,
      abs_of_nonneg (Real.rpow_nonneg hx _)]
  · rw [dualGradient_of_nonpos hq hx.le,abs_neg,abs_of_neg hx,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx.le) _)]

private theorem balancing_center {q : ℝ} (hq : 1 < q) (w c : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ h : ℝ, ∑ i, w i*dualGradient q ((c i-h)/2) = 0 := by
  let l := min (min (c 0) (c 1)) (min (c 2) (c 3))
  let u := max (max (c 0) (c 1)) (max (c 2) (c 3))
  have hl (i : Fin 4) : l ≤ c i := by fin_cases i <;> simp [l]
  have hu (i : Fin 4) : c i ≤ u := by fin_cases i <;> simp [u]
  let g (h : ℝ) := ∑ i, w i*dualGradient q ((c i-h)/2)
  have hc : Continuous g := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_dualGradient hq).comp
      ((continuous_const.sub continuous_id).div_const 2))
  have hgL : 0 ≤ g l := Finset.sum_nonneg fun i _ => by
    have hi : 0 ≤ (c i-l)/2 := by linarith only [hl i]
    rw [dualGradient_of_nonneg hq hi]
    exact mul_nonneg (hw i) (Real.rpow_nonneg hi _)
  have hgU : g u ≤ 0 := Finset.sum_nonpos fun i _ => by
    have hi : (c i-u)/2 ≤ 0 := by linarith only [hu i]
    rw [dualGradient_of_nonpos hq hi]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) (neg_nonpos.mpr
      (Real.rpow_nonneg (neg_nonneg.mpr hi) _))
  have hz := intermediate_value_Icc' ((hl 0).trans (hu 0)) hc.continuousOn
    (show (0:ℝ) ∈ Icc (g u) (g l) from ⟨hgU,hgL⟩)
  obtain ⟨h,_,hh⟩ := hz
  exact ⟨h,hh⟩

/-- The scalar moment inequality on the zero-sum subspace gives a translation budget. -/
theorem scalar_budget_of_primal_moment {p q k : ℝ} (hpq : p.HolderConjugate q)
    (w : Fin 4 → ℝ) (α : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (hα : ∀ j, 0 < α j) (hs : ∑ j, α j ≤ k)
    (hprimal : ∀ f : Fin 4 → ℝ, f 0+f 1+f 2+f 3=0 →
      (∑ j, (α j)^(1-p)*moment p (![f 0+f 1,f 0+f 2,f 0+f 3] j)) ≤
        ∑ i, (w i)^(1-p)*moment p (f i)) :
    ScalarBudget q w k := by
  refine ⟨α,fun j => (hα j).le,hs,?_⟩
  intro x
  let c := signCenters (x 0) (x 1) (x 2)
  have hq := hpq.symm.lt
  obtain ⟨h,hzero⟩ := balancing_center hq w c (fun i => (hw i).le)
  refine ⟨h,?_⟩
  let d (i : Fin 4) := (c i-h)/2
  let f (i : Fin 4) := w i*dualGradient q (d i)
  let y : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 0+f 3]
  let U := ∑ i, w i*moment q (d i)
  let W := ∑ j, α j*moment q (x j)
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hα i).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hf : f 0+f 1+f 2+f 3=0 := by simpa only [Fin.sum_univ_four] using hzero
  have hf_power (i : Fin 4) : (w i)^(1-p)*moment p (f i) = w i*moment q (d i) := by
    unfold f moment
    rw [abs_mul,abs_of_pos (hw i),abs_dualGradient hq,Real.mul_rpow (hw i).le
      (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _),
      hpq.symm.sub_one_mul_conj,← mul_assoc,← Real.rpow_add (hw i)]
    ring_nf
    rw [Real.rpow_one,mul_comm]
  have hUY : (∑ j, (α j)^(1-p)*moment p (y j)) ≤ U := by
    have hp := hprimal f hf
    simpa only [y,U,hf_power] using hp
  have hPair : U = ∑ j, x j*y j := by
    have hterm (i : Fin 4) : w i*moment q (d i) = d i*f i := by
      rw [← dualGradient_mul hq]
      dsimp only [f]
      ring
    simp_rw [U,hterm]
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    change
      ((x 0+x 1+x 2-h)/2)*f 0+((x 0-x 1-x 2-h)/2)*f 1+
        ((-x 0+x 1-x 2-h)/2)*f 2+((-x 0-x 1+x 2-h)/2)*f 3 =
        x 0*(f 0+f 1)+x 1*(f 0+f 2)+x 2*(f 0+f 3)
    linear_combination (-(x 0+x 1+x 2+h)/2)*hf
  let a (j : Fin 3) := (α j)^(1/q)*x j
  let b (j : Fin 3) := (α j)^(-(1/q))*y j
  have hpq' : (-(1/q))*p = 1-p := by
    rw [neg_mul, one_div,inv_mul_eq_div,hpq.div_conj_eq_sub_one]
    ring
  have hprod (j : Fin 3) : a j*b j=x j*y j := by
    dsimp only [a,b]
    calc
      _ = ((α j)^(1/q)*(α j)^(-(1/q)))*(x j*y j) := by ring
      _ = _ := by rw [← Real.rpow_add (hα j),add_neg_cancel,Real.rpow_zero,one_mul]
  have ha (j : Fin 3) : |a j|^q=α j*moment q (x j) := by
    dsimp only [a,moment]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hα j).le _),
      Real.mul_rpow (Real.rpow_nonneg (hα j).le _) (abs_nonneg _),
      ← Real.rpow_mul (hα j).le,one_div_mul_cancel (ne_of_gt (zero_lt_one.trans hq)),
      Real.rpow_one]
  have hb (j : Fin 3) : |b j|^p=(α j)^(1-p)*moment p (y j) := by
    dsimp only [b,moment]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hα j).le _),
      Real.mul_rpow (Real.rpow_nonneg (hα j).le _) (abs_nonneg _),
      ← Real.rpow_mul (hα j).le,hpq']
  have hUV : U ≤ W^(1/q)*U^(1/p) := by
    have hh := Real.inner_le_Lp_mul_Lq Finset.univ a b hpq.symm
    simp_rw [hprod,ha,hb,← hPair] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
        mul_nonneg (Real.rpow_nonneg (hα i).le _) (Real.rpow_nonneg (abs_nonneg _) _))
        hUY (one_div_nonneg.mpr (zero_lt_one.trans hpq.lt).le)) (Real.rpow_nonneg hW _))
  change U ≤ W
  rcases hU.eq_or_lt with h | h
  · rwa [← h]
  · have hpow : U^(1/q)*U^(1/p) = U := by
      rw [← Real.rpow_add h,one_div,one_div,add_comm,
        hpq.inv_add_inv_eq_one,Real.rpow_one]
    have hcomp := hpow.le.trans hUV
    have hl := le_of_mul_le_mul_right hcomp (Real.rpow_pos_of_pos h (1/p))
    exact (Real.rpow_le_rpow_iff hU hW (by positivity : 0 < 1/q)).mp hl


end HlawkaSchatten.Threshold

end

section
namespace HlawkaDualTwoLightBands
def FourMomentBudget (p C w₀ w₁ w₂ w₃ : ℝ) : Prop :=
  ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃≤C ∧
    ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
      a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
        w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p


end HlawkaDualTwoLightBands

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaDualTwoLightBands

namespace HlawkaDualTwoLightScalar

set_option autoImplicit false

theorem scalar_budget_of_four {p C : ℝ} (hp : 1<p) (w : Fin 4 → ℝ) (hw : ∀ i,0<w i)
    (h : FourMomentBudget p C (w 0) (w 1) (w 2) (w 3)) : ScalarBudget (p/(p-1)) w C := by
  obtain ⟨a,b,c,ha,hb,hc,hMass,hMoment⟩ := h
  let α : Fin 3 → ℝ := ![a,b,c]
  have hα (j : Fin 3) : 0<α j := by
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  have hpq : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  refine scalar_budget_of_primal_moment hpq w α hw hα ?_ ?_
  · rw [Fin.sum_univ_three]
    exact hMass
  · intro f hf
    rw [Fin.sum_univ_three,Fin.sum_univ_four]
    exact hMoment (f 0) (f 1) (f 2) (f 3) hf


end HlawkaDualTwoLightScalar

end

section
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaDualActivationMinorCap
theorem cyclic_trial_at_one {p : ℝ} (hp : 1<p) :
    (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤cyclicConstant p := by
  have hp₀ : 0<p := zero_lt_one.trans hp
  have hC : 1<(3:ℝ)^(1/p) := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1)
      (by norm_num : (1:ℝ)<3) (one_div_pos.mpr hp₀)
  have hB : cyclicB p 1=2 := by
    unfold cyclicB
    simp only [sub_self,abs_zero,Real.zero_rpow hp₀.ne',mul_zero,zero_add,
      ← Real.rpow_mul (by norm_num : 0≤(2:ℝ)),mul_one_div_cancel hp₀.ne',Real.rpow_one]
  have hA : cyclicA p 1=(3:ℝ)^(1/p) := by norm_num [cyclicA,Real.one_rpow]
  have base : cyclicRatio p 1=(3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1)) := by
    unfold cyclicRatio
    rw [hA,hB]
    norm_num only [sub_self,abs_zero,show 2-(1:ℝ)=1 by norm_num,mul_one,abs_one]
    field_simp [show (3:ℝ)^(1/p)-1≠0 by linarith only [hC]] <;> ring
  rw [← base]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaDualActivationMinorCap

end

section

open HlawkaDualTwoLightReserve HlawkaDualActivationMinorCap
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaDualTwoLightJointPositiveBounds

set_option autoImplicit false

private theorem exponent_between {x p a b T : ℝ} (hp₀ : a≤p) (hp₁ : p≤b) (ha : 2<a)
    (hx : 0<x) (h₀ : x^(2/(a-2))≤T) (h₁ : x^(2/(b-2))≤T) : x^(2/(p-2))≤T := by
  have hP : 2<p := ha.trans_le hp₀
  have hB : 2<b := hP.trans_le hp₁
  have ah : 0<a-2 := by linarith only [ha]
  have ph : 0<p-2 := by linarith only [hP]
  have bh : 0<b-2 := by linarith only [hB]
  by_cases h : x≤1
  · have order : 2/(b-2)≤2/(p-2) := (div_le_div_iff₀ bh ph).2 (by linarith only [hp₁])
    exact (Real.rpow_le_rpow_of_exponent_ge hx h order).trans h₁
  · have order : 2/(p-2)≤2/(a-2) := (div_le_div_iff₀ ph ah).2 (by linarith only [hp₀])
    exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) order).trans h₀

theorem rpow_cap {p lo hi w head k t γ : ℝ}
    (hlo : lo≤p) (hhi : p≤hi) (hl : 2<lo) (hw : 0≤w) (hHead : w≤head) (hH : head≤1/2)
    (hK : 1≤k) (trial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤k)
    (hT : 2≤t) (hT₁ : t≤(3:ℝ)^(1-1/lo))
    (hG : γ≤(hi/(hi-1))*(1-2*head)*(t-2)) :
    1+γ≤w*(1/k)^(p/(p-1))+(1-w)*(2-1/k)^(p/(p-1)) := by
  have hp : 1<p := by linarith only [hlo,hl]
  have hu : 1<hi := hp.trans_le hhi
  have q : 1≤p/(p-1) := (le_div_iff₀ (sub_pos.mpr hp)).2 (by linarith only)
  have qLo : hi/(hi-1)≤p/(p-1) := (div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hp)).2
    (by nlinarith only [hhi])
  have loPos : 0<lo := by linarith only [hl]
  have pPos : 0<p := by linarith only [hp]
  have exp : 1-(1:ℝ)/lo≤1-1/p := by
    have z := one_div_le_one_div_of_le loPos hlo
    linarith only [z]
  have tP := hT₁.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) exp)
  let a := (3:ℝ)^(1/p)
  have a1 : 1<a := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr pPos)
  have a0 : 0<a := zero_lt_one.trans a1
  have d0 : 0<3*(a-1) := by linarith only [a1]
  have kPos : 0<k := zero_lt_one.trans_le hK
  have inverse : 1/k≤3*(a-1)/a := by
    apply (div_le_div_iff₀ kPos a0).2
    have z := (div_le_iff₀ d0).1 trial
    nlinarith only [z]
  have repr : (3:ℝ)^(1-1/p)=3/a := by rw [Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [repr] at tP
  have gap : t-2≤1-1/k := by
    have identity : 3*(a-1)/a=3-3/a := by field_simp [a0.ne'] <;> ring
    rw [identity] at inverse
    linarith only [tP,inverse]
  have increased := mul_le_mul qLo (show 1-2*head≤1-2*w by linarith only [hHead])
    (show 0≤1-2*head by linarith only [hH]) (zero_le_one.trans q)
  have all := mul_le_mul increased gap (sub_nonneg.mpr hT)
    (mul_nonneg (zero_le_one.trans q) (by linarith only [hHead,hH]))
  have known := HlawkaDualInterpolation.light_cap_lower q hK hw (hHead.trans hH)
  exact (by linarith only [hG,all] : 1+γ≤1+(p/(p-1))*((1-2*w)*(1-1/k))).trans known

theorem interval_loss {p a b ρ R c u L M t : ℝ}
    (ha : 2<a) (hpa : a≤p) (hpb : p≤b) (hρ : 0<ρ) (hR : ρ≤R) (hR₁ : R≤1)
    (hc : 1≤c) (hu : R^(a-1)≤u) (hM : 0<M) (hML : c*u+M≤L)
    (he₀ : ((b-1)*c*R/M)^(2/(a-2))≤t) (he₁ : ((b-1)*c*R/M)^(2/(b-2))≤t) :
    let A := (p*(p-1)/2)*c
    let B := M*ρ^(1-p)
    c+B≤L*ρ^(1-p) ∧
      (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤((b-1)*(b-2)/2)*c*ρ^2*t := by
  let A := (p*(p-1)/2)*c
  let B := M*ρ^(1-p)
  change c+B≤L*ρ^(1-p) ∧ _
  have hp : 2<p := ha.trans_le hpa
  have hB : 2<b := hp.trans_le hpb
  have p0 : 0<p := by linarith only [hp]
  have r0 : 0<R := hρ.trans_le hR
  have c0 : 0<c := zero_lt_one.trans_le hc
  have ρPos : 0<ρ^(1-p) := Real.rpow_pos_of_pos hρ _
  have rPower : ρ^(p-1)≤u :=
    (Real.rpow_le_rpow hρ.le hR (show 0≤p-1 by linarith only [hp])).trans
      ((Real.rpow_le_rpow_of_exponent_ge r0 hR₁ (show a-1≤p-1 by linarith only [hpa])).trans hu)
  have cover : c*ρ^(p-1)+M≤L := (add_le_add (mul_le_mul_of_nonneg_left rPower c0.le) (le_refl M)).trans hML
  have inv : ρ^(p-1)*ρ^(1-p)=1 := by
    rw [←Real.rpow_add hρ,show p-1+(1-p)=0 by ring,Real.rpow_zero]
  have light := mul_le_mul_of_nonneg_right cover ρPos.le
  rw [add_mul,mul_assoc c,inv,mul_one] at light
  refine ⟨light,?_⟩
  let x := (p-1)*c*ρ/M
  let xMax := (b-1)*c*R/M
  let e := 2/(p-2)
  have xmax : x≤xMax := by
    dsimp [x,xMax]
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hpb 1) c0.le) hR hρ.le
      (mul_nonneg (by linarith only [hB]) c0.le)) hM.le
  have x0 : 0<x := by dsimp [x]; exact div_pos (mul_pos (mul_pos (by linarith only [hp]) c0) hρ) hM
  have e0 : 0<e := div_pos (by norm_num) (by linarith only [hp])
  have eFit : x^e≤t := (Real.rpow_le_rpow x0.le xmax e0.le).trans
    (exponent_between hpa hpb ha (x0.trans_le xmax) he₀ he₁)
  have q : 2*A/(p*B)=((p-1)*c/M)*ρ^(p-1) := by
    dsimp [A,B]
    rw [show 1-p=-(p-1) by ring,Real.rpow_neg hρ.le]
    field_simp [p0.ne',hM.ne',(Real.rpow_pos_of_pos hρ (p-1)).ne'] <;> ring
  have exp : (p-1)*e=2+e := by dsimp [e]; field_simp [show p-2≠0 by linarith only [hp]]; ring
  have rewritePow : (2*A/(p*B))^e=ρ^2*x^e := by
    have coeff : 0≤(p-1)*c/M := div_nonneg (mul_nonneg (by linarith only [hp]) c0.le) hM.le
    have xEq : x=((p-1)*c/M)*ρ := by dsimp [x]; ring
    rw [q,xEq,Real.mul_rpow coeff (Real.rpow_nonneg hρ.le _),←Real.rpow_mul hρ.le,exp,
      Real.rpow_add hρ,Real.rpow_two,Real.mul_rpow coeff hρ.le]
    ring
  have coat : (1-2/p)*A=(p-1)*(p-2)/2*c := by dsimp [A]; field_simp [p0.ne'] <;> ring
  have pcoef : (p-1)*(p-2)/2*c≤(b-1)*(b-2)/2*c := by
    have z := mul_le_mul (sub_le_sub_right hpb 1) (sub_le_sub_right hpb 2)
      (show 0≤p-2 by linarith only [hp]) (show 0≤b-1 by linarith only [hB])
    nlinarith only [mul_le_mul_of_nonneg_right z c0.le]
  have bNonneg : 0≤((b-1)*(b-2)/2)*c := mul_nonneg
    (div_nonneg (mul_nonneg (by linarith only [hB]) (by linarith only [hB])) (by norm_num)) c0.le
  change (1-2/p)*A*(2*A/(p*B))^e≤_
  rw [coat,rewritePow,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right pcoef (sq_nonneg ρ)) eFit
    (Real.rpow_nonneg x0.le _) (mul_nonneg bNonneg (sq_nonneg _))

theorem interval_analytic {p a b ρ R W γ c u L M t : ℝ}
    (ha : 2<a) (hpa : a≤p) (hpb : p≤b) (hρ : 0<ρ) (hR : ρ≤R) (hR₁ : R≤1)
    (hW : 0<W) (hW₁ : W≤1) (hγ : 0≤γ) (hγ₁ : b*γ≤1) (hc : 1≤c)
    (hu : R^(a-1)≤u) (hM : 0<M) (hML : c*u+M≤L)
    (he₀ : ((b-1)*c*R/M)^(2/(a-2))≤t) (he₁ : ((b-1)*c*R/M)^(2/(b-2))≤t)
    (fit : ((b-1)*(b-2)/2)*c*R^2*t≤(a-1)*γ*(1-b*γ)) :
    let A := (p*(p-1)/2)*c
    let B := M*ρ^(1-p)
    c+B≤L*ρ^(1-p) ∧
      (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤1-((W+γ)/W)^(1-p) := by
  let A := (p*(p-1)/2)*c
  let B := M*ρ^(1-p)
  let e := 2/(p-2)
  have hp : 2<p := ha.trans_le hpa
  have hB : 2<b := hp.trans_le hpb
  have c0 : 0<c := zero_lt_one.trans_le hc
  obtain ⟨light,raw⟩ := interval_loss ha hpa hpb hρ hR hR₁ hc hu hM hML he₀ he₁
  refine ⟨light,?_⟩
  have r2 : ρ^2≤R^2 := (sq_le_sq₀ hρ.le (hρ.trans_le hR).le).2 hR
  have x0 : 0≤(b-1)*c*R/M := div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hB]) c0.le)
    (hρ.trans_le hR).le) hM.le
  have t0 : 0≤t := (Real.rpow_nonneg x0 _).trans he₀
  have bNonneg : 0≤((b-1)*(b-2)/2)*c := mul_nonneg
    (div_nonneg (mul_nonneg (by linarith only [hB]) (by linarith only [hB])) (by norm_num)) c0.le
  have fit' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r2 bNonneg) t0
  have maxLoss : (1-2/p)*A*(2*A/(p*B))^e≤(a-1)*γ*(1-b*γ) := raw.trans (fit'.trans fit)
  have reserve : (a-1)*γ*(1-b*γ)≤(p-1)*γ*(1-p*γ) := by
    have pAbove : (a-1)*γ≤(p-1)*γ := mul_le_mul_of_nonneg_right (sub_le_sub_right hpa 1) hγ
    have pos : 0≤1-b*γ := sub_nonneg.mpr hγ₁
    have order : 1-b*γ≤1-p*γ := sub_le_sub_left (mul_le_mul_of_nonneg_right hpb hγ) _
    exact mul_le_mul pAbove order pos (mul_nonneg (by linarith only [hp]) hγ)
  have round := (one_sub_negative_power_bracket (show 0≤p-1 by linarith only [hp]) hγ).1
  rw [show -(p-1)=1-p by ring,show p-1+1=p by ring] at round
  have ratio : 1+γ≤(W+γ)/W := (le_div_iff₀ hW).2 (by nlinarith only [mul_le_of_le_one_right hγ hW₁])
  have power := Real.rpow_le_rpow_of_nonpos (show 0<1+γ by linarith only [hγ]) ratio
    (show 1-p≤0 by linarith only [hp])
  exact maxLoss.trans (reserve.trans (round.trans (sub_le_sub_left power _)))

theorem interval_light_mass {p a b ρ R W W₀ γ c u L M t ε E : ℝ}
    (ha : 2<a) (hpa : a≤p) (hpb : p≤b) (hρ : 0<ρ) (hR : ρ≤R) (hR₁ : R≤1)
    (hW₀ : 0<W₀) (hW : W₀≤W) (wScale : W*ρ^2≤W₀*R^2)
    (hε : 0≤ε) (hE : ε≤E) (hγ : 0≤γ) (hγ₁ : b*γ≤W₀) (hc : 1≤c)
    (hu : R^(a-1)≤u) (hM : 0<M) (hML : c*u+M≤L)
    (he₀ : ((b-1)*c*R/M)^(2/(a-2))≤t) (he₁ : ((b-1)*c*R/M)^(2/(b-2))≤t)
    (fit : W₀*E*((b-1)*(b-2)/2)*c*R^2*t≤(a-1)*γ*(1-b*γ/W₀)) :
    let A := (p*(p-1)/2)*c
    let B := M*ρ^(1-p)
    c+B≤L*ρ^(1-p) ∧
      ε*((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))≤1-((W+γ)/W)^(1-p) := by
  let A := (p*(p-1)/2)*c
  let B := M*ρ^(1-p)
  let d := (1-2/p)*A*(2*A/(p*B))^(2/(p-2))
  let C := ((b-1)*(b-2)/2)*c
  have hp : 2<p := ha.trans_le hpa
  have hB : 2<b := hp.trans_le hpb
  have c0 : 0<c := zero_lt_one.trans_le hc
  have w0 : 0<W := hW₀.trans_le hW
  obtain ⟨light,raw⟩ := interval_loss ha hpa hpb hρ hR hR₁ hc hu hM hML he₀ he₁
  change d≤C*ρ^2*t at raw
  change c+B≤L*ρ^(1-p) ∧ ε*d≤_
  refine ⟨light,?_⟩
  have x0 : 0≤(b-1)*c*R/M := div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hB]) c0.le)
    (hρ.trans_le hR).le) hM.le
  have t0 : 0≤t := (Real.rpow_nonneg x0 _).trans he₀
  have bNonneg : 0≤C := mul_nonneg
    (div_nonneg (mul_nonneg (by linarith only [hB]) (by linarith only [hB])) (by norm_num)) c0.le
  have route := mul_le_mul_of_nonneg_left raw (mul_nonneg w0.le hε)
  have geometric := mul_le_mul hE wScale (mul_nonneg w0.le (sq_nonneg ρ)) (hε.trans hE)
  have fit' := mul_le_mul_of_nonneg_right geometric (mul_nonneg bNonneg t0)
  have paid : W*(ε*d)≤(a-1)*γ*(1-b*γ/W₀) := by
    dsimp only [C] at route fit'
    nlinarith only [route,fit',fit]
  have g := div_le_div_of_nonneg_left hγ hW₀ hW
  have pγ := mul_le_mul hpb g (div_nonneg hγ w0.le) (by linarith only [hB])
  have order : 1-b*γ/W₀≤1-p*(γ/W) := by
    rw [show b*(γ/W₀)=b*γ/W₀ by ring] at pγ
    linarith only [pγ]
  have sign : 0≤1-b*γ/W₀ := sub_nonneg.mpr ((div_le_one hW₀).2 hγ₁)
  have pa := mul_le_mul_of_nonneg_right (sub_le_sub_right hpa 1) hγ
  have reserve : (a-1)*γ*(1-b*γ/W₀)≤(p-1)*γ*(1-p*(γ/W)) := by
    exact mul_le_mul pa order sign (mul_nonneg (by linarith only [hp]) hγ)
  have bracket := (one_sub_negative_power_bracket (show 0≤p-1 by linarith only [hp])
    (div_nonneg hγ w0.le)).1
  rw [show -(p-1)=1-p by ring,show p-1+1=p by ring,
    show 1+γ/W=(W+γ)/W by rw [add_div,div_self w0.ne']] at bracket
  have exactScale : W*((p-1)*(γ/W)*(1-p*(γ/W)))=(p-1)*γ*(1-p*(γ/W)) := by
    field_simp [w0.ne'] <;> ring
  have received := mul_le_mul_of_nonneg_left bracket w0.le
  rw [exactScale] at received
  have outcome := paid.trans (reserve.trans received)
  by_contra! error
  exact (not_lt_of_ge outcome) (mul_lt_mul_of_pos_left error w0)


end HlawkaDualTwoLightJointPositiveBounds

end

section
namespace HlawkaDualHalfCapContinuation
theorem light_cap_centered_tilt {q K w : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2)
    (hK : 1 ≤ K) (hw : w ≤ 1/2) :
    1+q*(q-1)/2*(1-1/K)^2 + (1/2-w)*(q+1)*(1-1/K) ≤
      w*(1/K)^q+(1-w)*(2-1/K)^q := by
  open HlawkaDualInterpolation in
  have center := light_cap_centered_quadratic hq₁ hq₂ hK (w := 1/2) le_rfl
  have hK₀ := zero_lt_one.trans_le hK
  have hInv : 1/K ≤ 1 := (div_le_iff₀ hK₀).2 (by simpa only [one_mul] using hK)
  have small : (1/K)^q ≤ 1/K := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (one_div_pos.mpr hK₀) hInv hq₁
  have large : 1+q*(1-1/K) ≤ (2-1/K)^q := by
    simpa using HlawkaDualInterpolation.light_cap_lower hq₁ hK (w := 0) le_rfl (by norm_num)
  have changeSide : (q+1)*(1-1/K) ≤ (2-1/K)^q-(1/K)^q := by
    linarith only [small,large,show (q+1)*(1-1/K)=q*(1-1/K)+1-1/K by ring]
  have side := mul_le_mul_of_nonneg_left changeSide (sub_nonneg.mpr hw)
  calc
    _ ≤ 1/2*(1/K)^q+(1-1/2)*(2-1/K)^q + (1/2-w)*((2-1/K)^q-(1/K)^q) := by
      nlinarith only [center,side]
    _ = _ := by ring


end HlawkaDualHalfCapContinuation

end

section

open HlawkaDualTwoLightJointPositiveBounds

namespace HlawkaDualTwoLightJointPositiveCentered

set_option autoImplicit false

private theorem trial_gap {p lo K t : ℝ} (hlo : lo≤p) (hl : 2<lo)
    (hK : 1≤K) (trial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤K)
    (ht : t≤(3:ℝ)^(1-1/lo)) : t-2≤1-1/K := by
  have lp : 0<lo := by linarith only [hl]
  have pp : 0<p := lp.trans_le hlo
  have exp : 1-(1:ℝ)/lo≤1-1/p := by linarith only [one_div_le_one_div_of_le lp hlo]
  have swing := ht.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) exp)
  let a := (3:ℝ)^(1/p)
  have a1 : 1<a := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr pp)
  have a0 : 0<a := zero_lt_one.trans a1
  have d0 : 0<3*(a-1) := by linarith only [a1]
  have kPos : 0<K := zero_lt_one.trans_le hK
  have inverse : 1/K≤3*(a-1)/a := by
    apply (div_le_div_iff₀ kPos a0).2
    nlinarith only [(div_le_iff₀ d0).1 trial]
  have repr : (3:ℝ)^(1-1/p)=3/a := by rw [Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [repr] at swing
  have identity : 3*(a-1)/a=3-3/a := by field_simp [a0.ne'] <;> ring
  rw [identity] at inverse
  linarith only [swing,inverse]

theorem rpow_cap_centered {p lo hi w head k t γ : ℝ}
    (hlo : lo≤p) (hhi : p≤hi) (hl : 2<lo) (hw : 0≤w) (hHead : w≤head) (hH : head≤1/2)
    (hK : 1≤k) (trial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤k)
    (hT : 2≤t) (hT₁ : t≤(3:ℝ)^(1-1/lo))
    (hG : let r := hi/(hi-1); let d := t-2;
      γ≤max (r*(1-2*head)*d) (r*(r-1)/2*d^2+(1/2-head)*(r+1)*d)) :
    1+γ≤w*(1/k)^(p/(p-1))+(1-w)*(2-1/k)^(p/(p-1)) := by
  let r := hi/(hi-1)
  let d := t-2
  let q := p/(p-1)
  let e := 1-1/k
  change γ≤max (r*(1-2*head)*d) (r*(r-1)/2*d^2+(1/2-head)*(r+1)*d) at hG
  by_cases h : r*(r-1)/2*d^2+(1/2-head)*(r+1)*d≤r*(1-2*head)*d
  · exact rpow_cap hlo hhi hl hw hHead hH hK trial hT hT₁
      (by simpa only [max_eq_left h] using hG)
  have hp : 1<p := by linarith only [hl,hlo]
  have hu : 1<hi := hp.trans_le hhi
  have hr : 1≤r := (le_div_iff₀ (sub_pos.mpr hu)).2 (by linarith)
  have hq : r≤q := (div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hp)).2 (by nlinarith only [hhi])
  have hq2 : q≤2 := (div_le_iff₀ (sub_pos.mpr hp)).2 (by linarith only [hl,hlo])
  have d0 : 0≤d := sub_nonneg.mpr hT
  have de : d≤e := trial_gap hlo hl hK trial hT₁
  have d2 := (sq_le_sq₀ d0 (d0.trans de)).2 de
  have qord : r*(r-1)≤q*(q-1) := mul_le_mul hq (sub_le_sub_right hq 1)
    (sub_nonneg.mpr hr) (zero_le_one.trans (hr.trans hq))
  have qdiv : r*(r-1)/2≤q*(q-1)/2 := by linarith only [qord]
  have qnon : 0≤q*(q-1)/2 := div_nonneg (mul_nonneg (zero_le_one.trans (hr.trans hq))
    (sub_nonneg.mpr (hr.trans hq))) (by norm_num)
  have quad := mul_le_mul qdiv d2 (sq_nonneg _) qnon
  have qt : r+1≤q+1 := add_le_add hq (le_refl (1:ℝ))
  have mass : 1/2-head≤1/2-w := sub_le_sub_left hHead _
  have w0 : 0≤1/2-w := sub_nonneg.mpr (hHead.trans hH)
  have tm := mul_le_mul mass qt (by linarith only [hr]) w0
  have tilt := mul_le_mul tm de d0 (mul_nonneg w0 (by linarith only [hr,hq]))
  have selected : γ≤r*(r-1)/2*d^2+(1/2-head)*(r+1)*d := by
    simpa only [max_eq_right (le_of_not_ge h)] using hG
  have cap := HlawkaDualHalfCapContinuation.light_cap_centered_tilt (hr.trans hq) hq2 hK (hHead.trans hH)
  exact (by linarith only [selected,quad,tilt] :
    1+γ≤1+q*(q-1)/2*e^2+(1/2-w)*(q+1)*e).trans cap


end HlawkaDualTwoLightJointPositiveCentered

end

section

open Set HlawkaDualTwoLightJointPower HlawkaDualTwoLightJointPositiveBounds
open HlawkaDualTwoLightJointPositiveCentered HlawkaDualTwoLightScalar
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaDualTwoLightJointPositiveRatio

set_option autoImplicit false

noncomputable def lightRatio (u v : ℝ) : ℝ :=
  let η := (u-v)/(u+v)
  (1-|η|)/(1+|η|)

theorem lightRatio_mem {u v : ℝ} (hu : 0<u) (hv : 0<v) : lightRatio u v∈Ioc (0:ℝ) 1 := by
  let η := (u-v)/(u+v)
  have hη : |η|<1 := by
    dsimp [η]
    rw [abs_div,abs_of_pos (add_pos hu hv),div_lt_iff₀ (add_pos hu hv),one_mul,abs_lt]
    exact ⟨by linarith only [hu],by linarith only [hv]⟩
  have hM : 0<1+|η| := by positivity
  exact ⟨div_pos (sub_pos.mpr hη) hM,(div_le_one hM).2 (by linarith only [abs_nonneg η])⟩

structure Window where
  lo : ℝ
  hi : ℝ
  width : ℝ
  head : ℝ
  ratioLo : ℝ
  ratioHi : ℝ
  c : ℝ
  level : ℝ
  u : ℝ
  m : ℝ
  t : ℝ
  gamma : ℝ
  trial : ℝ

noncomputable def Window.rho (D : Window) : ℝ := D.width/(1-D.width)
noncomputable def Window.arg (D : Window) : ℝ := (D.hi-1)*D.c*D.rho/D.m
noncomputable def Window.epsilon (D : Window) : ℝ := 2*D.ratioHi/(1+D.ratioHi)

structure Window.Valid (D : Window) : Prop where
  pFloor : 2<D.lo
  widthCeil : D.width<1
  headCeil : D.head≤1/2
  curvaturePos : 1≤D.c
  curvature : (2:ℝ)^(D.hi-3)≤D.c
  rhoCeil : D.rho≤1
  rhoPower : D.rho^(D.lo-1)≤D.u
  lightPos : 0<D.m
  lightRoom : D.c*D.u+D.m≤D.level
  exponentLo : D.arg^(2/(D.lo-2))≤D.t
  exponentHi : D.arg^(2/(D.hi-2))≤D.t
  gammaPos : 0≤D.gamma
  gammaCeil : D.hi*D.gamma≤1-D.width
  trialPos : 2≤D.trial
  trialPower : D.trial≤(3:ℝ)^(1-1/D.lo)
  gammaFit : let r := D.hi/(D.hi-1); let d := D.trial-2;
    D.gamma≤max (r*(1-2*D.head)*d) (r*(r-1)/2*d^2+(1/2-D.head)*(r+1)*d)
  reserveFit : (1-D.width)*D.epsilon*((D.hi-1)*(D.hi-2)/2)*D.c*D.rho^2*D.t≤
    (D.lo-1)*D.gamma*(1-D.hi*D.gamma/(1-D.width))
  angles : ∀ p∈Icc D.lo D.hi, ∀ r : ℝ, 0<r → D.ratioLo≤r → ∀ x : ℝ, D.level≤joint p r x

def Window.pair (D : Window) (u v : ℝ) : Prop :=
  u+v≤D.width ∧ lightRatio u v∈Icc D.ratioLo D.ratioHi

private theorem rho_weight {s W S : ℝ} (hs : 0≤s) (hS : s≤S) (h₁ : S<1)
    (hm : W+s=1) : W*(s/W)^2≤(1-S)*(S/(1-S))^2 := by
  have W₀ : 0<1-S := sub_pos.mpr h₁
  have scale : 1-S≤W := by linarith only [hS,hm]
  have w₀ : 0<W := W₀.trans_le scale
  have rs : s^2≤S^2 := (sq_le_sq₀ hs (hs.trans hS)).2 hS
  rw [show W*(s/W)^2=s^2/W by field_simp [w₀.ne'] <;> ring,
    show (1-S)*(S/(1-S))^2=S^2/(1-S) by field_simp [W₀.ne'] <;> ring]
  exact (div_le_div_of_nonneg_right rs w₀.le).trans (div_le_div_of_nonneg_left (sq_nonneg S) W₀ scale)

private theorem light_mass_bound {u v R : ℝ} (hu : 0<u) (hv : 0<v) (hR : lightRatio u v≤R) :
    let η := (u-v)/(u+v)
    1-|η|≤2*R/(1+R) := by
  let η := (u-v)/(u+v)
  let ε := 1-|η|
  let M := 1+|η|
  let r := lightRatio u v
  have r₀ : 0<r := (lightRatio_mem hu hv).1
  have R₀ : 0<R := r₀.trans_le hR
  have M₀ : 0<M := by dsimp [M]; positivity
  have ep : (2*r)/(1+r)=ε := by
    have total : M+ε=2 := by dsimp [M,ε]; ring
    change (2*(ε/M))/(1+ε/M)=ε
    rw [show 1+ε/M=(M+ε)/M by rw [add_div,div_self M₀.ne'],total]
    field_simp [M₀.ne']
  change ε≤2*R/(1+R)
  rw [←ep]
  exact (div_le_div_iff₀ (by linarith only [r₀]) (by linarith only [R₀])).2 (by nlinarith only [hR])

private theorem moment {D : Window} (h : D.Valid) {p : ℝ} (hp : p∈Icc D.lo D.hi)
    {w₀ w₁ w₂ w₃ : ℝ} (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hPair : D.pair w₂ w₃) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1+D.gamma ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  let s := w₂+w₃
  let W := w₀+w₁
  let ρ := s/W
  let η := (w₂-w₃)/s
  let r := lightRatio w₂ w₃
  let ε := 1-|η|
  have hs : 0<s := add_pos hw₂ hw₃
  have hW : 0<W := add_pos hw₀ hw₁
  have hρ : 0<ρ := div_pos hs hW
  have pp : 2<p := h.pFloor.trans_le hp.1
  have hsum : W+s=1 := by dsimp [W,s]; linarith only [hMass]
  have width : s≤D.width := hPair.1
  have W₀ : 0<1-D.width := sub_pos.mpr h.widthCeil
  have scale : 1-D.width≤W := by linarith only [width,hsum]
  have rho : ρ≤D.rho := by
    apply (div_le_div_iff₀ hW W₀).2
    rw [show W=1-s by linarith only [hsum]]
    nlinarith only [width]
  have r0 : 0<r := (lightRatio_mem hw₂ hw₃).1
  have hη : |η|<1 := by
    dsimp [η,s]
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,one_mul,abs_lt]
    exact ⟨by linarith only [hw₂],by linarith only [hw₃]⟩
  have eps0 : 0≤ε := by
    exact sub_nonneg.mpr hη.le
  have eps : ε≤D.epsilon := light_mass_bound hw₂ hw₃ hPair.2.2
  have curv := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show p-3≤D.hi-3 by linarith only [hp.2])).trans h.curvature
  let A := (p*(p-1)/2)*D.c
  let B := D.m*ρ^(1-p)
  have hA : 0<A := mul_pos (div_pos (mul_pos (by linarith only [pp]) (by linarith only [pp])) (by norm_num))
    (zero_lt_one.trans_le h.curvaturePos)
  have hB : 0<B := mul_pos h.lightPos (Real.rpow_pos_of_pos hρ _)
  obtain ⟨light,reserve⟩ := interval_light_mass h.pFloor hp.1 hp.2 hρ rho h.rhoCeil W₀ scale
    (rho_weight hs.le width h.widthCeil hsum) eps0 eps h.gammaPos h.gammaCeil h.curvaturePos h.rhoPower
    h.lightPos h.lightRoom h.exponentLo h.exponentHi h.reserveFit
  exact HlawkaDualTwoLightJointPositive.positive_cap_budget_light_mass pp hw₀ hw₁ hw₂ hw₃ hMass
    h.gammaPos hA hB h.curvaturePos curv le_rfl r0 le_rfl (h.angles p hp r r0 hPair.2.1) light reserve

theorem scalar_of_window {D : Window} (h : D.Valid) {p : ℝ} (hp : p∈Icc D.lo D.hi)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (head : w 0≤D.head)
    (hPair : D.pair (w 2) (w 3) ∨ D.pair (w 1) (w 3) ∨ D.pair (w 2) (w 1)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp' : 1<p := by linarith only [h.pFloor,hp.1]
  have hCap := rpow_cap_centered hp.1 hp.2 h.pFloor (hw 0).le head h.headCeil (one_le_cyclicConstant hp')
    (HlawkaDualActivationMinorCap.cyclic_trial_at_one hp') h.trialPos h.trialPower h.gammaFit
  have total : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using hMass
  apply scalar_budget_of_four hp' w hw
  rcases hPair with h1|h1|h1
  · obtain ⟨a,b,c,ha,hb,hc,hABC,hF⟩ := moment h hp (hw 0) (hw 1) (hw 2) (hw 3) total h1
    exact ⟨a,b,c,ha,hb,hc,hABC.le.trans hCap,hF⟩
  · obtain ⟨a,b,c,ha,hb,hc,hABC,hF⟩ := moment h hp (hw 0) (hw 2) (hw 1) (hw 3)
      (by linarith only [total]) h1
    refine ⟨b,a,c,hb,ha,hc,by linarith only [hABC,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have z := hF f₀ f₂ f₁ f₃ (by linarith only [hf])
    linarith only [z]
  · obtain ⟨a,b,c,ha,hb,hc,hABC,hF⟩ := moment h hp (hw 0) (hw 3) (hw 2) (hw 1)
      (by linarith only [total]) h1
    refine ⟨c,b,a,hc,hb,ha,by linarith only [hABC,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have z := hF f₀ f₃ f₂ f₁ (by linarith only [hf])
    linarith only [z]


end HlawkaDualTwoLightJointPositiveRatio

end

section
namespace HlawkaDualHalfFar
theorem power_enclosure {x lower upper : ℝ} {n d : ℕ}
    (hx : 0 ≤ x) (hl : 0 ≤ lower) (hu : 0 ≤ upper) (hd : 0 < d)
    (hL : lower^d ≤ x^n) (hU : x^n ≤ upper^d) :
    lower ≤ x^((n:ℝ)/d) ∧ x^((n:ℝ)/d) ≤ upper := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have exponent : ((n:ℝ)/d)*(d:ℝ)=(n:ℝ) := div_mul_cancel₀ _ hd'.ne'
  have value : (x^((n:ℝ)/d))^(d:ℝ)=x^n := by
    rw [← Real.rpow_mul hx, exponent, Real.rpow_natCast]
  have nonnegative := Real.rpow_nonneg hx ((n:ℝ)/d)
  refine ⟨(Real.rpow_le_rpow_iff hl nonnegative hd').1 ?_,
    (Real.rpow_le_rpow_iff nonnegative hu hd').1 ?_⟩
  · rwa [value, Real.rpow_natCast]
  · rwa [value, Real.rpow_natCast]


end HlawkaDualHalfFar

end

section
open HlawkaDualHalfFar
namespace HlawkaDualHalfFarRational
structure PowerBounds where
  lower : ℚ
  upper : ℚ

def PowerBounds.valid (b : PowerBounds) (x : ℚ) (n d : ℕ) : Prop :=
  0≤x ∧ 0≤b.lower ∧ 0≤b.upper ∧ b.lower^d≤x^n ∧ x^n≤b.upper^d

theorem PowerBounds.sound {b : PowerBounds} {x : ℚ} {n d : ℕ} (hd : 0<d)
    (h : b.valid x n d) : (b.lower:ℝ)≤(x:ℝ)^((n:ℝ)/d) ∧ (x:ℝ)^((n:ℝ)/d)≤(b.upper:ℝ) := by
  exact power_enclosure (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2.1)
    hd (by exact_mod_cast h.2.2.2.1) (by exact_mod_cast h.2.2.2.2)


end HlawkaDualHalfFarRational

end

section

open Set HlawkaDualTwoLightJointPower HlawkaDualTwoLightPower HlawkaDualHalfFarRational

namespace HlawkaDualTwoLightJointInterval

set_option autoImplicit false

private theorem lower_power {x a : ℚ} {n d : ℕ} (hd : 0<d)
    (hx : 0≤x) (ha : 0≤a) (hpow : a^d≤x^n) :
    (a:ℝ)≤(x:ℝ)^((n:ℝ)/d) :=
  (PowerBounds.sound (b:=⟨a,(max 1 x)^n⟩) hd
    ⟨hx,ha,pow_nonneg (zero_le_one.trans (le_max_left (1:ℚ) x)) n,hpow,by
      have base := pow_le_pow_left₀ hx (le_max_right 1 x) n
      have hi : (1:ℚ)≤(max 1 x)^n := one_le_pow₀ (le_max_left 1 x)
      exact base.trans (le_self_pow₀ hi hd.ne')⟩).1

private theorem lower_between {x y z p a b : ℝ} (ha : 0≤a) (hp₀ : a≤p) (hp₁ : p≤b)
    (hx : 0≤x) (hxy : x≤y) (lo : z≤x^a) (hi : z≤x^b) : z≤y^p := by
  refine le_trans ?_ (Real.rpow_le_rpow hx hxy (ha.trans hp₀))
  by_cases hx₁ : x≤1
  · exact hi.trans (Real.rpow_le_rpow_of_exponent_ge' hx hx₁ (ha.trans hp₀) hp₁)
  · exact lo.trans (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx₁) hp₀)

structure Params where
  pLowNum : ℕ
  pLowDen : ℕ
  pHighNum : ℕ
  pHighDen : ℕ
  ratio : ℚ
  level : ℚ

noncomputable def Params.pLo (z : Params) : ℝ := z.pLowNum/z.pLowDen
noncomputable def Params.pHi (z : Params) : ℝ := z.pHighNum/z.pHighDen

def Cell.Valid (Z : Params) (l u a b c : ℚ) : Prop :=
  let x := l+1
  let y := max (l-Z.ratio) (max (Z.ratio-u) 0)
  let z := max |l| |u|
  0≤x ∧ z≤1 ∧ 0≤a ∧ 0≤b ∧ 0≤c ∧
    a^Z.pLowDen≤x^Z.pLowNum ∧ a^Z.pHighDen≤x^Z.pHighNum ∧
    b^Z.pLowDen≤y^Z.pLowNum ∧ b^Z.pHighDen≤y^Z.pHighNum ∧ z^Z.pLowNum≤c^Z.pLowDen ∧
    Z.level≤(a+b/Z.ratio-(1+1/Z.ratio)*c)/2

instance (Z : Params) (l u a b c : ℚ) : Decidable (Cell.Valid Z l u a b c) := by
  unfold Cell.Valid
  infer_instance

theorem Cell.sound {Z : Params} {l u a b c : ℚ} {x p : ℝ} (h : Cell.Valid Z l u a b c)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio)
    (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (hx : x∈Icc (l:ℝ) (u:ℝ)) :
    (Z.level:ℝ)≤joint p Z.ratio x := by
  obtain ⟨nonnegL,normU,a0,b0,c0,a10,a4,b10,b4,c10,endGap⟩ := h
  let y := max (l-Z.ratio) (max (Z.ratio-u) 0)
  let r : ℝ := Z.ratio
  have r0 : 0<r := by dsimp [r]; exact_mod_cast hr
  have h0 : 0≤Z.pLo := by unfold Params.pLo; positivity
  have l1 : (0:ℝ)≤(l:ℝ)+1 := by exact_mod_cast nonnegL
  have y0 : 0≤y := le_trans (le_max_right (Z.ratio-u) 0) (le_max_right _ _)
  have yCast : (y:ℝ)=max ((l:ℝ)-r) (max (r-(u:ℝ)) 0) := by dsimp [y,r]; push_cast; rfl
  have rlower : (y:ℝ)≤|x-r| := by
    rw [yCast,max_le_iff,max_le_iff]
    exact ⟨(sub_le_sub_right hx.1 r).trans (le_abs_self _),
      (sub_le_sub_left hx.2 r).trans (by simpa only [neg_sub] using neg_le_abs (x-r)),abs_nonneg _⟩
  have y0' : (0:ℝ)≤y := by exact_mod_cast y0
  have left := lower_between h0 hp₀ hp₁ l1 (add_le_add hx.1 (le_refl (1:ℝ)))
    (by have z := lower_power hD₀ nonnegL a0 a10; push_cast at z; exact z)
    (by have z := lower_power hD₁ nonnegL a0 a4; push_cast at z; exact z)
  have right := lower_between h0 hp₀ hp₁ y0' rlower
    (lower_power hD₀ y0 b0 b10) (lower_power hD₁ y0 b0 b4)
  have z0 : 0≤max |l| |u| := le_trans (abs_nonneg l) (le_max_left _ _)
  have al : |(l:ℝ)|≤((max |l| |u|:ℚ):ℝ) := by exact_mod_cast (le_max_left |l| |u|)
  have au : |(u:ℝ)|≤((max |l| |u|:ℚ):ℝ) := by exact_mod_cast (le_max_right |l| |u|)
  have X := abs_le.mpr ⟨(abs_le.mp al).1.trans hx.1,hx.2.trans (abs_le.mp au).2⟩
  have X1 : |x|≤1 := X.trans (by exact_mod_cast normU)
  have C := (PowerBounds.sound (b:=⟨0,c⟩) hD₀ ⟨z0,le_rfl,c0,
    by simp [zero_pow hD₀.ne',pow_nonneg z0],c10⟩).2
  have rz : |x|^p≤(c:ℝ) := (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) X1 h0 hp₀).trans
    ((Real.rpow_le_rpow (abs_nonneg _) X h0).trans C)
  have core : (Z.level:ℝ)≤(a+b/r-(1+1/r)*c)/2 := by
    have z : ((Z.level:ℚ):ℝ)≤(((a+b/Z.ratio-(1+1/Z.ratio)*c)/2:ℚ):ℝ) := Rat.cast_le.2 endGap
    simpa only [r,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat] using z
  change (Z.level:ℝ)≤(|x+1|^p+|x-r|^p/r-(1+1/r)*|x|^p)/2
  rw [abs_of_nonneg (l1.trans (add_le_add hx.1 (le_refl (1:ℝ))))]
  have plus := div_le_div_of_nonneg_right right r0.le
  have minus := mul_le_mul_of_nonneg_left rz (by positivity : 0≤1+1/r)
  linarith only [left,plus,minus,core]

inductive Cover where
  | cell (a b c : ℚ)
  | split (mid : ℚ) (lower upper : Cover)

def Cover.check (Z : Params) (lo hi : ℚ) : Cover→Bool
  | .cell a b c => decide (Cell.Valid Z lo hi a b c)
  | .split mid L R => L.check Z lo mid && R.check Z mid hi

theorem Cover.sound {Z : Params} {lo hi : ℚ} {tree : Cover} (h : tree.check Z lo hi=true)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio)
    {x p : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (hx : x∈Icc (lo:ℝ) (hi:ℝ)) :
    (Z.level:ℝ)≤joint p Z.ratio x := by
  induction tree generalizing lo hi with
  | cell a b c => exact Cell.sound (of_decide_eq_true h) hD₀ hD₁ hr hp₀ hp₁ hx
  | split mid L R ihL ihR =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    by_cases lower : x≤(mid:ℝ)
    · exact ihL l ⟨hx.1,lower⟩
    · exact ihR r ⟨le_of_not_ge lower,hx.2⟩

theorem whole_of_compact {Z : Params} (hr : 0<Z.ratio) (ha : 2<Z.pLo)
    (hL₀ : (Z.level:ℝ)≤Z.pLo/4)
    {T : ℝ} (hT0 : 0≤T) (hT : T≤(1/2:ℝ)^(Z.pHi-2))
    (fit : (Z.level:ℝ)≤(Z.pLo*(Z.pLo-1)/4)*T)
    {p : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi)
    (compact : ∀ x∈Icc (-1:ℝ) (1/2), (Z.level:ℝ)≤joint p Z.ratio x)
    (x : ℝ) : (Z.level:ℝ)≤joint p Z.ratio x := by
  have hp : 2<p := ha.trans_le hp₀
  have r0 : (0:ℝ)<Z.ratio := by exact_mod_cast hr
  have p0 : 0<p := by linarith only [hp]
  have p10 : 0<p-1 := by linarith only [hp]
  have C0 : 0≤p*(p-1)/2 := div_nonneg (mul_nonneg p0.le p10.le) (by norm_num)
  rw [joint_divergence r0]
  have second := div_nonneg (divergence_nonneg (p:=p) (b:=x) (h:=-(Z.ratio:ℝ)) hp) r0.le
  by_cases lower : -1≤x
  · by_cases upper : x≤1/2
    · rw [←joint_divergence r0]
      exact compact x ⟨lower,upper⟩
    · have x0 : 0≤x := by linarith only [lt_of_not_ge upper]
      have xhalf : (1/2:ℝ)≤|x| := by rw [abs_of_nonneg x0]; exact le_of_not_ge upper
      have S := hT.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2)
        (by norm_num) (show p-2≤Z.pHi-2 by linarith only [hp₁]))
      have pow := S.trans (Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1/2) xhalf
        (show 0≤p-2 by linarith only [hp]))
      have coeff : Z.pLo*(Z.pLo-1)/4≤p*(p-1)/4 := by
        have z := mul_le_mul hp₀ (sub_le_sub_right hp₀ 1) (show 0≤Z.pLo-1 by linarith only [ha]) p0.le
        linarith only [z]
      have z := fit.trans (mul_le_mul coeff pow hT0 (by linarith only [C0]))
      have h := aligned_quadratic (p:=p) (b:=x) (h:=1) hp (by simpa using x0)
      norm_num at h
      linarith only [h,second,z]
  · have x1 : 1≤|x| := by
      rw [abs_of_nonpos (by linarith only [lt_of_not_ge lower])]
      linarith only [lt_of_not_ge lower]
    have px := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) x1 (show 0≤p-2 by linarith only [hp])
    rw [Real.one_rpow] at px
    have h := HlawkaDualTwoLightActivation055.divergence_sharp_quadratic (p:=p) (b:=x) (h:=1) hp
    have z := mul_le_mul_of_nonneg_left px (by linarith only [p0] : 0≤p/2)
    norm_num at h z
    linarith only [h,z,second,hL₀,hp₀]

theorem whole {Z : Params} {tree : Cover} (h : tree.check Z (-1) (1/2)=true)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio) (ha : 2<Z.pLo)
    (hL₀ : (Z.level:ℝ)≤Z.pLo/4)
    {T : ℝ} (hT0 : 0≤T) (hT : T≤(1/2:ℝ)^(Z.pHi-2))
    (fit : (Z.level:ℝ)≤(Z.pLo*(Z.pLo-1)/4)*T)
    {p : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (x : ℝ) : (Z.level:ℝ)≤joint p Z.ratio x :=
  whole_of_compact hr ha hL₀ hT0 hT fit hp₀ hp₁
    (fun _ hx ↦ Cover.sound h hD₀ hD₁ hr hp₀ hp₁ (by norm_num; exact hx)) x

theorem universal_of_exponent {p pHi L r x : ℝ} (hp : 2<p) (hpHi : p≤pHi) (hr : 0<r)
    (hL : L≤(1/2:ℝ)^(pHi-1)) : L≤joint p r x := by
  have base := hL.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2)
    (by norm_num) (show p-1≤pHi-1 by linarith only [hpHi]))
  have upper : (1/2:ℝ)^(p-1)=(2:ℝ)^(1-p) := by
    rw [Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow,
      show 1-p=-(p-1) by ring,Real.rpow_neg (by norm_num),one_div]
  rw [upper] at base
  have B := HlawkaTwoPlusTwo.power_bregman (p:=p) (a:=x) (b:=x+1) hp
  rw [show x+1-x=1 by ring,abs_one,Real.one_rpow,mul_one] at B
  have first : (2:ℝ)^(2-p)≤divergence p x 1 := by unfold divergence; linarith only [B]
  have second := div_nonneg (divergence_nonneg (p:=p) (b:=x) (h:=-r) hp) hr.le
  have shift : (2:ℝ)^(2-p)=2*(2:ℝ)^(1-p) := by
    rw [show (2:ℝ)-p=1+(1-p) by ring,Real.rpow_add (by norm_num),Real.rpow_one]
  rw [joint_divergence hr]
  linarith only [base,first,second,shift]


end HlawkaDualTwoLightJointInterval

end

section

open Set HlawkaTwoPlusTwo HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualTwoLightJointPower HlawkaDualTwoLightJointInterval HlawkaDualHalfFarRational

namespace HlawkaDualTwoLightJointTangent

set_option autoImplicit false

private theorem convex_abs {p : ℝ} (hp : 2<p) : ConvexOn ℝ univ (fun x : ℝ ↦ |x|^p) := by
  have eq : divergence p 0=(fun x : ℝ ↦ |x|^p) := by
    funext x
    simp [divergence,signedPower,Real.zero_rpow (show p≠0 by linarith only [hp]),
      Real.zero_rpow (show p-1≠0 by linarith only [hp])]
  rw [←eq]
  exact divergence_convex hp

private theorem bound {p r l u a b dl du el eu c d L x : ℝ}
    (hp : 2<p) (hr : 0<r) (hl : l<u)
    (hx : x∈Icc l u)
    (ha : a≤|(l+u)/2+1|^p) (hb : b≤|(l+u)/2-r|^p)
    (hDl : dl≤p*signedPower (p-1) ((l+u)/2+1)) (hDu : p*signedPower (p-1) ((l+u)/2+1)≤du)
    (hEl : el≤p*signedPower (p-1) ((l+u)/2-r)) (hEu : p*signedPower (p-1) ((l+u)/2-r)≤eu)
    (hc : |l|^p≤c) (hd : |u|^p≤d)
    (hL₀ : 2*L≤a+(l-(l+u)/2)*du+(b+(l-(l+u)/2)*eu)/r-(1+1/r)*c)
    (hL₁ : 2*L≤a+(u-(l+u)/2)*dl+(b+(u-(l+u)/2)*el)/r-(1+1/r)*d) :
    L≤joint p r x := by
  let m := (l+u)/2
  let D := p*signedPower (p-1) (m+1)
  let E := p*signedPower (p-1) (m-r)
  let F (z : ℝ) := |m+1|^p+(z-m)*D+(|m-r|^p+(z-m)*E)/r
  have hR : 0≤1+1/r := by positivity
  have left : 2*L≤F l-(1+1/r)*c := by
    have neg : l-m≤0 := by dsimp [m]; linarith only [hl]
    have a0 := add_le_add ha (mul_le_mul_of_nonpos_left hDu neg)
    have b0 := add_le_add hb (mul_le_mul_of_nonpos_left hEu neg)
    have rise := add_le_add a0 (div_le_div_of_nonneg_right b0 hr.le)
    exact hL₀.trans (sub_le_sub_right rise _)
  have right : 2*L≤F u-(1+1/r)*d := by
    have pos : 0≤u-m := by dsimp [m]; linarith only [hl]
    have a0 := add_le_add ha (mul_le_mul_of_nonneg_left hDl pos)
    have b0 := add_le_add hb (mul_le_mul_of_nonneg_left hEl pos)
    have rise := add_le_add a0 (div_le_div_of_nonneg_right b0 hr.le)
    exact hL₁.trans (sub_le_sub_right rise _)
  let t := (x-l)/(u-l)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hl.le)
  have hU : t≤1 := (div_le_one (sub_pos.mpr hl)).2 (sub_le_sub_right hx.2 l)
  have repr : (1-t)*l+t*u=x := by
    dsimp [t]
    field_simp [show u-l≠0 by linarith only [hl]] <;> ring
  have hN : |x|^p≤(1-t)*c+t*d := by
    have H := (convex_abs hp).2 (mem_univ l) (mem_univ u) (sub_nonneg.mpr hU) ht (by ring : 1-t+t=1)
    simp only [smul_eq_mul,repr] at H
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hU)) (mul_le_mul_of_nonneg_left hd ht))
  have fline : F x=(1-t)*F l+t*F u := by
    rw [←repr]
    dsimp [F]
    ring
  have from_left := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hU)
  have from_right := mul_le_mul_of_nonneg_left right ht
  have join : 2*L≤F x-(1+1/r)*|x|^p := by
    rw [fline]
    nlinarith only [from_left,from_right,mul_le_mul_of_nonneg_left hN hR]
  have A := divergence_nonneg (p:=p) (b:=m+1) (h:=x-m) hp
  have B := divergence_nonneg (p:=p) (b:=m-r) (h:=x-m) hp
  unfold divergence at A B
  rw [show m+1+(x-m)=x+1 by ring] at A
  rw [show m-r+(x-m)=x-r by ring] at B
  have linA : |m+1|^p+(x-m)*D≤|x+1|^p := by dsimp [D]; nlinarith only [A]
  have linB : |m-r|^p+(x-m)*E≤|x-r|^p := by dsimp [E]; nlinarith only [B]
  have root := add_le_add linA (div_le_div_of_nonneg_right linB hr.le)
  change F x≤_ at root
  unfold joint
  linarith only [join,root]

private def qLo (Z : Params) : ℚ := Z.pLowNum/Z.pLowDen
private def qHi (Z : Params) : ℚ := Z.pHighNum/Z.pHighDen

private def lowSlope (Z : Params) (x : ℚ) (d : PowerBounds) : ℚ :=
  if 0≤x then qLo Z*d.lower else -qHi Z*d.upper

private def highSlope (Z : Params) (x : ℚ) (d : PowerBounds) : ℚ :=
  if 0≤x then qHi Z*d.upper else -qLo Z*d.lower

structure CellData where
  first : PowerBounds
  second : PowerBounds
  slopeFirst : PowerBounds
  slopeSecond : PowerBounds
  leftAbsolute : PowerBounds
  rightAbsolute : PowerBounds

def CellData.Valid (Z : Params) (lo hi : ℚ) (X : CellData) : Prop :=
  let m := (lo+hi)/2
  let x := m+1
  let y := m-Z.ratio
  let r := Z.ratio
  lo<hi ∧ |lo|≤1 ∧ |hi|≤1 ∧
  X.first.valid |x| Z.pLowNum Z.pLowDen ∧ X.first.valid |x| Z.pHighNum Z.pHighDen ∧
  X.second.valid |y| Z.pLowNum Z.pLowDen ∧ X.second.valid |y| Z.pHighNum Z.pHighDen ∧
  X.slopeFirst.valid |x| (Z.pLowNum-Z.pLowDen) Z.pLowDen ∧ X.slopeFirst.valid |x| (Z.pHighNum-Z.pHighDen) Z.pHighDen ∧
  X.slopeSecond.valid |y| (Z.pLowNum-Z.pLowDen) Z.pLowDen ∧ X.slopeSecond.valid |y| (Z.pHighNum-Z.pHighDen) Z.pHighDen ∧
  X.leftAbsolute.valid |lo| Z.pLowNum Z.pLowDen ∧ X.rightAbsolute.valid |hi| Z.pLowNum Z.pLowDen ∧
  (2*Z.level≤X.first.lower+(lo-m)*highSlope Z x X.slopeFirst+
    (X.second.lower+(lo-m)*highSlope Z y X.slopeSecond)/r-(1+1/r)*X.leftAbsolute.upper) ∧
  (2*Z.level≤X.first.lower+(hi-m)*lowSlope Z x X.slopeFirst+
    (X.second.lower+(hi-m)*lowSlope Z y X.slopeSecond)/r-(1+1/r)*X.rightAbsolute.upper)

instance (Z : Params) (lo hi : ℚ) (X : CellData) : Decidable (CellData.Valid Z lo hi X) := by
  unfold CellData.Valid PowerBounds.valid
  infer_instance

private theorem power_between {a b p x lo hi : ℝ} (ha : 0≤a) (hp₀ : a≤p) (hp₁ : p≤b)
    (hx : 0≤x) (L : lo≤x^a ∧ x^a≤hi) (U : lo≤x^b ∧ x^b≤hi) : lo≤x^p ∧ x^p≤hi := by
  by_cases h : x≤1
  · exact ⟨U.1.trans (Real.rpow_le_rpow_of_exponent_ge' hx h (ha.trans hp₀) hp₁),
      (Real.rpow_le_rpow_of_exponent_ge' hx h ha hp₀).trans L.2⟩
  · exact ⟨L.1.trans (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp₀),
      (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp₁).trans U.2⟩

private theorem pLow_shift {Z : Params} (h : 0<Z.pLowDen) (n : Z.pLowDen≤Z.pLowNum) :
    ((Z.pLowNum-Z.pLowDen:ℕ):ℝ)/Z.pLowDen=Z.pLo-1 := by
  have hd : (Z.pLowDen:ℝ)≠0 := by exact_mod_cast h.ne'
  rw [Nat.cast_sub n,sub_div,div_self hd]
  rfl

private theorem pHigh_shift {Z : Params} (h : 0<Z.pHighDen) (n : Z.pHighDen≤Z.pHighNum) :
    ((Z.pHighNum-Z.pHighDen:ℕ):ℝ)/Z.pHighDen=Z.pHi-1 := by
  have hd : (Z.pHighDen:ℝ)≠0 := by exact_mod_cast h.ne'
  rw [Nat.cast_sub n,sub_div,div_self hd]
  rfl

private theorem slope_sound {Z : Params} {x : ℚ} {d : PowerBounds} {p : ℝ}
    (hp : 2<Z.pLo) (hPL : Z.pLo≤p) (hPU : p≤Z.pHi)
    (H : (d.lower:ℝ)≤|(x:ℝ)|^(p-1) ∧ |(x:ℝ)|^(p-1)≤(d.upper:ℝ)) (hL0 : 0≤d.lower) :
    (lowSlope Z x d:ℝ)≤p*signedPower (p-1) x ∧ p*signedPower (p-1) x≤(highSlope Z x d:ℝ) := by
  have hR : 0<Z.pLo := by linarith only [hp]
  have hL : 0≤(d.lower:ℝ) := by exact_mod_cast hL0
  have low := mul_le_mul hPL H.1 hL (hR.le.trans hPL)
  have up := mul_le_mul hPU H.2 (Real.rpow_nonneg (abs_nonneg _) _) (hR.le.trans (hPL.trans hPU))
  unfold lowSlope highSlope
  by_cases hx : 0≤x
  · have hs : (0:ℝ)≤x := by exact_mod_cast hx
    rw [if_pos hx,if_pos hx,Rat.cast_mul,Rat.cast_mul]
    have identity : signedPower (p-1) x=|(x:ℝ)|^(p-1) := by simp [signedPower,hs,abs_of_nonneg hs]
    rw [identity]
    simpa only [qLo,qHi,Params.pLo,Params.pHi,Rat.cast_div,Rat.cast_natCast] using And.intro low up
  · have hs : (x:ℝ)<0 := by exact_mod_cast lt_of_not_ge hx
    rw [if_neg hx,if_neg hx,Rat.cast_mul,Rat.cast_mul,Rat.cast_neg,Rat.cast_neg]
    have identity : signedPower (p-1) x=-|(x:ℝ)|^(p-1) := by simp [signedPower,hs.not_ge,abs_of_neg hs]
    rw [identity,mul_neg]
    simpa only [qLo,qHi,Params.pLo,Params.pHi,Rat.cast_div,Rat.cast_natCast,neg_mul] using
      And.intro (neg_le_neg up) (neg_le_neg low)

theorem CellData.sound {Z : Params} {lo hi : ℚ} {X : CellData} (h : X.Valid Z lo hi)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio) (hh : 2<Z.pLo)
    (hn₀ : Z.pLowDen≤Z.pLowNum) (hn₁ : Z.pHighDen≤Z.pHighNum)
    {p x : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (hx : x∈Icc (lo:ℝ) (hi:ℝ)) :
    (Z.level:ℝ)≤joint p Z.ratio x := by
  obtain ⟨width,unitL,unitU,a0,a1,b0,b1,n0,n1,m0,m1,c1,d1,endL,endU⟩ := h
  let s := (lo+hi)/2
  let a := s+1
  let b := s-Z.ratio
  have hp : 2<p := hh.trans_le hp₀
  have h0 : 0≤Z.pLo := by linarith only [hh]
  have ht : (0:ℝ)<Z.ratio := by exact_mod_cast hr
  have valA := power_between h0 hp₀ hp₁ (abs_nonneg (a:ℝ))
    (by simpa only [Params.pLo,Rat.cast_abs] using (PowerBounds.sound hD₀ a0))
    (by simpa only [Params.pHi,Rat.cast_abs] using (PowerBounds.sound hD₁ a1))
  have valB := power_between h0 hp₀ hp₁ (abs_nonneg (b:ℝ))
    (by simpa only [Params.pLo,Rat.cast_abs] using (PowerBounds.sound hD₀ b0))
    (by simpa only [Params.pHi,Rat.cast_abs] using (PowerBounds.sound hD₁ b1))
  have h0' : 0≤Z.pLo-1 := by linarith only [hh]
  have slA := power_between h0' (sub_le_sub_right hp₀ 1) (sub_le_sub_right hp₁ 1) (abs_nonneg (a:ℝ))
    (by simpa only [pLow_shift hD₀ hn₀,Rat.cast_abs] using (PowerBounds.sound hD₀ n0))
    (by simpa only [pHigh_shift hD₁ hn₁,Rat.cast_abs] using (PowerBounds.sound hD₁ n1))
  have slB := power_between h0' (sub_le_sub_right hp₀ 1) (sub_le_sub_right hp₁ 1) (abs_nonneg (b:ℝ))
    (by simpa only [pLow_shift hD₀ hn₀,Rat.cast_abs] using (PowerBounds.sound hD₀ m0))
    (by simpa only [pHigh_shift hD₁ hn₁,Rat.cast_abs] using (PowerBounds.sound hD₁ m1))
  have slopeA := slope_sound hh hp₀ hp₁ slA n0.2.1
  have slopeB := slope_sound hh hp₀ hp₁ slB m0.2.1
  have ul : |(lo:ℝ)|≤1 := by exact_mod_cast unitL
  have uu : |(hi:ℝ)|≤1 := by exact_mod_cast unitU
  have cl := (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ul h0 hp₀).trans
    (by simpa only [Params.pLo,Rat.cast_abs] using (PowerBounds.sound hD₀ c1).2)
  have cu := (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) uu h0 hp₀).trans
    (by simpa only [Params.pLo,Rat.cast_abs] using (PowerBounds.sound hD₀ d1).2)
  have eL : (2:ℝ)*(Z.level:ℝ)≤(X.first.lower:ℝ)+((lo:ℝ)-(s:ℝ))*(highSlope Z a X.slopeFirst:ℝ)+
      ((X.second.lower:ℝ)+((lo:ℝ)-(s:ℝ))*(highSlope Z b X.slopeSecond:ℝ))/(Z.ratio:ℝ)-
      (1+1/(Z.ratio:ℝ))*(X.leftAbsolute.upper:ℝ) := by exact_mod_cast endL
  have eU : (2:ℝ)*(Z.level:ℝ)≤(X.first.lower:ℝ)+((hi:ℝ)-(s:ℝ))*(lowSlope Z a X.slopeFirst:ℝ)+
      ((X.second.lower:ℝ)+((hi:ℝ)-(s:ℝ))*(lowSlope Z b X.slopeSecond:ℝ))/(Z.ratio:ℝ)-
      (1+1/(Z.ratio:ℝ))*(X.rightAbsolute.upper:ℝ) := by exact_mod_cast endU
  dsimp only [a,b,s] at valA valB slopeA slopeB eL eU
  push_cast at valA valB slopeA slopeB eL eU
  exact bound hp ht (by exact_mod_cast width) hx valA.1 valB.1 slopeA.1 slopeA.2 slopeB.1 slopeB.2 cl cu eL eU

inductive Cover where
  | cell (a b c : ℚ)
  | tangent (x : CellData)
  | split (mid : ℚ) (lower upper : Cover)

def Cover.check (Z : Params) (lo hi : ℚ) : Cover→Bool
  | .cell a b c => decide (Cell.Valid Z lo hi a b c)
  | .tangent x => decide (x.Valid Z lo hi)
  | .split mid L R => L.check Z lo mid && R.check Z mid hi

theorem Cover.sound {Z : Params} {lo hi : ℚ} {tree : Cover} (h : tree.check Z lo hi=true)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio) (hh : 2<Z.pLo)
    (hn₀ : Z.pLowDen≤Z.pLowNum) (hn₁ : Z.pHighDen≤Z.pHighNum)
    {x p : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (hx : x∈Icc (lo:ℝ) (hi:ℝ)) :
    (Z.level:ℝ)≤joint p Z.ratio x := by
  induction tree generalizing lo hi with
  | cell a b c => exact Cell.sound (of_decide_eq_true h) hD₀ hD₁ hr hp₀ hp₁ hx
  | tangent z => exact CellData.sound (of_decide_eq_true h) hD₀ hD₁ hr hh hn₀ hn₁ hp₀ hp₁ hx
  | split mid L R ihL ihR =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    by_cases lower : x≤(mid:ℝ)
    · exact ihL l ⟨hx.1,lower⟩
    · exact ihR r ⟨le_of_not_ge lower,hx.2⟩


end HlawkaDualTwoLightJointTangent

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(0:ℝ),(1/16:ℝ),(1:ℝ),(583124158847/2000000000000:ℝ),(89780533781/2500000000000:ℝ),(2556498659111/10000000000000:ℝ),(2216522674063/2000000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(5541306685157/5000000000000:ℚ),(2216522674063/2000000000000:ℚ)⟩) (x:=(231156250000000/222415383342657:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(11041513550589/10000000000000:ℚ),(1104151355059/1000000000000:ℚ)⟩) (x:=(231156250000000/222415383342657:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(583124158847/2000000000000:ℚ),(728905198559/2500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=569) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num; exact lb)


end HlawkaDualTwoLightRatio130P0R0

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (1/16:ℚ),(7/20:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(13931815109/10000000000000:ℚ),(186136277/125000000000:ℚ)⟩,⟨(915576046751/1000000000000:ℚ),(9163939591457/10000000000000:ℚ)⟩,⟨(14860602783/1000000000000:ℚ),(79418144849/5000000000000:ℚ)⟩,⟨(1890221515873/2000000000000:ℚ),(472977527301/500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(353097208283/625000000000:ℚ),(5649555332529/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5895765259/200000000000:ℚ),(61099049801/2000000000000:ℚ)⟩,⟨(629603764509/1250000000000:ℚ),(2535961101983/5000000000000:ℚ)⟩,⟨(1048136046047/10000000000000:ℚ),(217241065959/2000000000000:ℚ)⟩,⟨(1611785637143/2500000000000:ℚ),(1623015105269/2500000000000:ℚ)⟩,⟨(353097208283/625000000000:ℚ),(5649555332529/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(909313663839/10000000000000:ℚ),(931655651943/10000000000000:ℚ)⟩,⟨(2902160399093/10000000000000:ℚ),(587747341213/2000000000000:ℚ)⟩,⟨(2155410166137/10000000000000:ℚ),(2208368952753/10000000000000:ℚ)⟩,⟨(906040319717/2000000000000:ℚ),(2293648160831/5000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(175619240007/1000000000000:ℚ),(1756192400071/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1587917002823/10000000000000:ℚ),(323555213349/2000000000000:ℚ)⟩,⟨(373981648081/2000000000000:ℚ),(1901919772913/10000000000000:ℚ)⟩,⟨(192474788221/625000000000:ℚ),(1568752549571/5000000000000:ℚ)⟩,⟨(683852156491/2000000000000:ℚ),(1738898078091/5000000000000:ℚ)⟩,⟨(175619240007/1000000000000:ℚ),(1756192400071/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(113248349113/500000000000:ℚ),(2299275744017/10000000000000:ℚ)⟩,⟨(1275782824177/10000000000000:ℚ),(1302655656809/10000000000000:ℚ)⟩,⟨(154621745989/400000000000:ℚ),(392409726979/1000000000000:ℚ)⟩,⟨(2677052483519/10000000000000:ℚ),(2733441378221/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(753945746461/10000000000000:ℚ),(376972873231/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1402449559843/5000000000000:ℚ),(710307489743/2500000000000:ℚ)⟩,⟨(956868812709/10000000000000:ℚ),(979873425419/10000000000000:ℚ)⟩,⟨(1108108294197/2500000000000:ℚ),(2244922436719/5000000000000:ℚ)⟩,⟨(2226894691397/10000000000000:ℚ),(570108174789/2500000000000:ℚ)⟩,⟨(753945746461/10000000000000:ℚ),(376972873231/5000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩⟩)) (.split (-19/64:ℚ) (.split (-41/128:ℚ) (.tangent ⟨⟨(1629748799813/5000000000000:ℚ),(1648349889427/5000000000000:ℚ)⟩,⟨(37742761023/500000000000:ℚ),(193715281487/2500000000000:ℚ)⟩,⟨(4879715704703/10000000000000:ℚ),(4935410195243/10000000000000:ℚ)⟩,⟨(15306371203/80000000000:ℚ),(982002219023/5000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(109211456249/2500000000000:ℚ),(436845824997/10000000000000:ℚ)⟩⟩) (.split (-79/256:ℚ) (.tangent ⟨⟨(27370375331/78125000000:ℚ),(3540806367611/10000000000000:ℚ)⟩,⟨(133015816427/2000000000000:ℚ),(34179067629/500000000000:ℚ)⟩,⟨(511038438089/1000000000000:ℚ),(2582468461847/5000000000000:ℚ)⟩,⟨(882177435371/5000000000000:ℚ),(113339913381/625000000000:ℚ)⟩,⟨(109211456249/2500000000000:ℚ),(436845824997/10000000000000:ℚ)⟩,⟨(78857788249/2000000000000:ℚ),(197144470623/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1836161097807/5000000000000:ℚ),(3709754767497/10000000000000:ℚ)⟩,⟨(609213267433/10000000000000:ℚ),(156679448417/2500000000000:ℚ)⟩,⟨(164585868711/312500000000:ℚ),(5320432607727/10000000000000:ℚ)⟩,⟨(417001594821/2500000000000:ℚ),(171593321047/1000000000000:ℚ)⟩,⟨(78857788249/2000000000000:ℚ),(197144470623/5000000000000:ℚ)⟩,⟨(70893671711/2000000000000:ℚ),(88617089639/2500000000000:ℚ)⟩⟩))) (.split (-35/128:ℚ) (.split (-73/256:ℚ) (.tangent ⟨⟨(3846360467209/10000000000000:ℚ),(97093651609/250000000000:ℚ)⟩,⟨(55644555877/1000000000000:ℚ),(57295918803/1000000000000:ℚ)⟩,⟨(1356292396151/2500000000000:ℚ),(5477900784993/10000000000000:ℚ)⟩,⟨(787016922901/5000000000000:ℚ),(1620746432437/10000000000000:ℚ)⟩,⟨(70893671711/2000000000000:ℚ),(88617089639/2500000000000:ℚ)⟩,⟨(317305763561/10000000000000:ℚ),(158652881781/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4025589745591/10000000000000:ℚ),(4062843692251/10000000000000:ℚ)⟩,⟨(126674581259/2500000000000:ℚ),(522230510501/10000000000000:ℚ)⟩,⟨(87275658441/156250000000:ℚ),(1127466650641/2000000000000:ℚ)⟩,⟨(741227264053/5000000000000:ℚ),(95493579063/625000000000:ℚ)⟩,⟨(317305763561/10000000000000:ℚ),(158652881781/5000000000000:ℚ)⟩,⟨(282722065763/10000000000000:ℚ),(70680516441/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(4304312517909/10000000000000:ℚ),(868240524851/2000000000000:ℚ)⟩,⟨(27348101879/625000000000:ℚ),(112913237039/2500000000000:ℚ)⟩,⟨(5830179918437/10000000000000:ℚ),(588014746989/1000000000000:ℚ)⟩,⟨(168701544121/1250000000000:ℚ),(348262514241/2500000000000:ℚ)⟩,⟨(282722065763/10000000000000:ℚ),(70680516441/2500000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩)))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.split (-29/128:ℚ) (.tangent ⟨⟨(234736570577/500000000000:ℚ),(4730807499889/10000000000000:ℚ)⟩,⟨(71046941693/2000000000000:ℚ),(367442671203/10000000000000:ℚ)⟩,⟨(1540834924813/2500000000000:ℚ),(6210701128059/10000000000000:ℚ)⟩,⟨(1181040069703/10000000000000:ℚ),(1221627582179/10000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(168564872999/10000000000000:ℚ),(168564873/10000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1276776563169/2500000000000:ℚ),(1285491655839/2500000000000:ℚ)⟩,⟨(141776891713/5000000000000:ℚ),(58793667239/2000000000000:ℚ)⟩,⟨(813071642217/1250000000000:ℚ),(818621551977/1250000000000:ℚ)⟩,⟨(511195553219/5000000000000:ℚ),(529971084971/5000000000000:ℚ)⟩,⟨(168564872999/10000000000000:ℚ),(168564873/10000000000:ℚ)⟩,⟨(124838715197/10000000000000:ℚ),(62419357599/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(2883990522733/5000000000000:ℚ),(362512656037/625000000000:ℚ)⟩,⟨(194579242683/10000000000000:ℚ),(20249636961/1000000000000:ℚ)⟩,⟨(7031443560187/10000000000000:ℚ),(883840380433/1250000000000:ℚ)⟩,⟨(803423969791/10000000000000:ℚ),(836114042259/10000000000000:ℚ)⟩,⟨(124838715197/10000000000000:ℚ),(62419357599/5000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(9380701707/1250000000000:ℚ),(78856038527/10000000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(27289314057/625000000000:ℚ),(45879876961/1000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.cell (8358583826129/10000000000000:ℚ) (0:ℚ) (32847516221/10000000000000:ℚ))) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(850084461577/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(1/16:ℝ),(1/8:ℝ),(1:ℝ),(7/20:ℝ),(89780533781/2500000000000:ℝ),(785219466219/2500000000000:ℝ),(1626190432973/2500000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(6400701443817/10000000000000:ℚ),(3200350721909/5000000000000:ℚ)⟩) (x:=(57789062500000/68314093561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(6504761731891/10000000000000:ℚ),(1626190432973/2500000000000:ℚ)⟩) (x:=(57789062500000/68314093561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (1/8:ℚ),(187/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(13931815109/10000000000000:ℚ),(186136277/125000000000:ℚ)⟩,⟨(10883056761671/10000000000000:ℚ),(2723119902909/2500000000000:ℚ)⟩,⟨(14860602783/1000000000000:ℚ),(79418144849/5000000000000:ℚ)⟩,⟨(10553267162833/10000000000000:ℚ),(10562404471889/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(353097208283/625000000000:ℚ),(5649555332529/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5895765259/200000000000:ℚ),(61099049801/2000000000000:ℚ)⟩,⟨(6237530378689/10000000000000:ℚ),(6267407183753/10000000000000:ℚ)⟩,⟨(1048136046047/10000000000000:ℚ),(217241065959/2000000000000:ℚ)⟩,⟨(1478525719393/2000000000000:ℚ),(1857009535927/2500000000000:ℚ)⟩,⟨(353097208283/625000000000:ℚ),(5649555332529/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(909313663839/10000000000000:ℚ),(931655651943/10000000000000:ℚ)⟩,⟨(3758696630293/10000000000000:ℚ),(3796116082983/10000000000000:ℚ)⟩,⟨(2155410166137/10000000000000:ℚ),(2208368952753/10000000000000:ℚ)⟩,⟨(1069140374839/2000000000000:ℚ),(2699460325677/5000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(175619240007/1000000000000:ℚ),(1756192400071/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1587917002823/10000000000000:ℚ),(323555213349/2000000000000:ℚ)⟩,⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(192474788221/625000000000:ℚ),(1568752549571/5000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(175619240007/1000000000000:ℚ),(1756192400071/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.tangent ⟨⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(1587917002823/10000000000000:ℚ),(323555213349/2000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(192474788221/625000000000:ℚ),(1568752549571/5000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(3420851539293/10000000000000:ℚ),(1729101679003/5000000000000:ℚ)⟩,⟨(1056688878323/10000000000000:ℚ),(135125853331/1250000000000:ℚ)⟩,⟨(5032976977351/10000000000000:ℚ),(5087931377297/10000000000000:ℚ)⟩,⟨(2372915375883/10000000000000:ℚ),(2427524101947/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(70893671711/2000000000000:ℚ),(88617089639/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(411717184787/1000000000000:ℚ),(4154327131793/10000000000000:ℚ)⟩,⟨(387900824649/5000000000000:ℚ),(15922841183/200000000000:ℚ)⟩,⟨(113332902479/200000000000:ℚ),(2858891789621/5000000000000:ℚ)⟩,⟨(1947110021769/10000000000000:ℚ),(1998160462179/10000000000000:ℚ)⟩,⟨(70893671711/2000000000000:ℚ),(88617089639/2500000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5321691015737/10000000000000:ℚ),(5355784028571/10000000000000:ℚ)⟩,⟨(452373064487/10000000000000:ℚ),(233387792581/5000000000000:ℚ)⟩,⟨(208693765323/312500000000:ℚ),(6720983878991/10000000000000:ℚ)⟩,⟨(1378660767963/10000000000000:ℚ),(1422554164301/10000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(22204694473/1250000000000:ℚ),(92517957907/5000000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(378960119007/5000000000000:ℚ),(394743287069/5000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.cell (8358583826129/10000000000000:ℚ) (0:ℚ) (32847516221/10000000000000:ℚ))) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(1/8:ℝ),(5/32:ℝ),(1:ℝ),(187/500:ℝ),(89780533781/2500000000000:ℝ),(845219466219/2500000000000:ℝ),(269158335733/500000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1314897068867/2500000000000:ℚ),(5259588275469/10000000000000:ℚ)⟩) (x:=(57789062500000/73534093561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(5383166714659/10000000000000:ℚ),(269158335733/500000000000:ℚ)⟩) (x:=(57789062500000/73534093561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (5/32:ℚ),(79/200:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(13931815109/10000000000000:ℚ),(186136277/125000000000:ℚ)⟩,⟨(11814207149723/10000000000000:ℚ),(591718417673/500000000000:ℚ)⟩,⟨(14860602783/1000000000000:ℚ),(79418144849/5000000000000:ℚ)⟩,⟨(5559626893987/5000000000000:ℚ),(11138229038551/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(353097208283/625000000000:ℚ),(5649555332529/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5895765259/200000000000:ℚ),(61099049801/2000000000000:ℚ)⟩,⟨(6900667822981/10000000000000:ℚ),(3463316246237/5000000000000:ℚ)⟩,⟨(1048136046047/10000000000000:ℚ),(217241065959/2000000000000:ℚ)⟩,⟨(3943238755989/5000000000000:ℚ),(791615141997/1000000000000:ℚ)⟩,⟨(353097208283/625000000000:ℚ),(5649555332529/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.tangent ⟨⟨(1218523040691/10000000000000:ℚ),(1244768306407/10000000000000:ℚ)⟩,⟨(882801851449/2500000000000:ℚ),(3568616933101/10000000000000:ℚ)⟩,⟨(2599515820141/10000000000000:ℚ),(1327752860167/5000000000000:ℚ)⟩,⟨(2568150840579/5000000000000:ℚ),(324419721191/625000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(373981648081/2000000000000:ℚ),(1901919772913/10000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(683852156491/2000000000000:ℚ),(1738898078091/5000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(3420851539293/10000000000000:ℚ),(1729101679003/5000000000000:ℚ)⟩,⟨(1275782824177/10000000000000:ℚ),(1302655656809/10000000000000:ℚ)⟩,⟨(5032976977351/10000000000000:ℚ),(5087931377297/10000000000000:ℚ)⟩,⟨(2677052483519/10000000000000:ℚ),(2733441378221/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(70893671711/2000000000000:ℚ),(88617089639/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(411717184787/1000000000000:ℚ),(4154327131793/10000000000000:ℚ)⟩,⟨(956868812709/10000000000000:ℚ),(979873425419/10000000000000:ℚ)⟩,⟨(113332902479/200000000000:ℚ),(2858891789621/5000000000000:ℚ)⟩,⟨(2226894691397/10000000000000:ℚ),(570108174789/2500000000000:ℚ)⟩,⟨(70893671711/2000000000000:ℚ),(88617089639/2500000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(2449070755491/5000000000000:ℚ),(4933661721647/10000000000000:ℚ)⟩,⟨(2776791551/40000000000:ℚ),(356600385133/5000000000000:ℚ)⟩,⟨(3166475320231/5000000000000:ℚ),(6378875761321/10000000000000:ℚ)⟩,⟨(36268297809/200000000000:ℚ),(1863055073347/10000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(124838715197/10000000000000:ℚ),(62419357599/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2883990522733/5000000000000:ℚ),(362512656037/625000000000:ℚ)⟩,⟨(19317318817/400000000000:ℚ),(497978779343/10000000000000:ℚ)⟩,⟨(7031443560187/10000000000000:ℚ),(883840380433/1250000000000:ℚ)⟩,⟨(287513582393/2000000000000:ℚ),(1482355436183/10000000000000:ℚ)⟩,⟨(124838715197/10000000000000:ℚ),(62419357599/5000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(125752658123/5000000000000:ℚ),(52211912437/2000000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(236710885879/2500000000000:ℚ),(491406234701/5000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.cell (8358583826129/10000000000000:ℚ) (329211669/5000000000000:ℚ) (32847516221/10000000000000:ℚ))) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(28793951189/5000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(184281287611/5000000000000:ℚ),(388315785531/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(5/32:ℝ),(3/16:ℝ),(1:ℝ),(79/200:ℝ),(89780533781/2500000000000:ℝ),(897719466219/2500000000000:ℝ),(2305369890431/5000000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(13996260983/31250000000:ℚ),(4478803514561/10000000000000:ℚ)⟩) (x:=(57789062500000/78101593561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(4610739780861/10000000000000:ℚ),(2305369890431/5000000000000:ℚ)⟩) (x:=(57789062500000/78101593561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (3/16:ℚ),(207/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1218523040691/10000000000000:ℚ),(1244768306407/10000000000000:ℚ)⟩,⟨(1997677440689/5000000000000:ℚ),(126019899911/312500000000:ℚ)⟩,⟨(2599515820141/10000000000000:ℚ),(1327752860167/5000000000000:ℚ)⟩,⟨(5558754617569/10000000000000:ℚ),(5610625109081/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(2182059930957/10000000000000:ℚ),(2215949264467/10000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(943593483657/2500000000000:ℚ),(3832993322321/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(3420851539293/10000000000000:ℚ),(1729101679003/5000000000000:ℚ)⟩,⟨(190246744999/1250000000000:ℚ),(1551259000211/10000000000000:ℚ)⟩,⟨(5032976977351/10000000000000:ℚ),(5087931377297/10000000000000:ℚ)⟩,⟨(599423590397/2000000000000:ℚ),(3054786954261/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(70893671711/2000000000000:ℚ),(88617089639/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(411717184787/1000000000000:ℚ),(4154327131793/10000000000000:ℚ)⟩,⟨(232587057067/2000000000000:ℚ),(118854496197/1000000000000:ℚ)⟩,⟨(113332902479/200000000000:ℚ),(2858891789621/5000000000000:ℚ)⟩,⟨(2522978246151/10000000000000:ℚ),(1289269111289/5000000000000:ℚ)⟩,⟨(70893671711/2000000000000:ℚ),(88617089639/2500000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(2449070755491/5000000000000:ℚ),(4933661721647/10000000000000:ℚ)⟩,⟨(431649465669/5000000000000:ℚ),(884975453501/10000000000000:ℚ)⟩,⟨(3166475320231/5000000000000:ℚ),(6378875761321/10000000000000:ℚ)⟩,⟨(1042474181239/5000000000000:ℚ),(1068649604227/5000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(124838715197/10000000000000:ℚ),(62419357599/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2883990522733/5000000000000:ℚ),(362512656037/625000000000:ℚ)⟩,⟨(618307001953/10000000000000:ℚ),(63597741449/1000000000000:ℚ)⟩,⟨(7031443560187/10000000000000:ℚ),(883840380433/1250000000000:ℚ)⟩,⟨(841949960107/5000000000000:ℚ),(1732023596907/10000000000000:ℚ)⟩,⟨(124838715197/10000000000000:ℚ),(62419357599/5000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(171282743957/5000000000000:ℚ),(88617089639/2500000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(230780960279/2000000000000:ℚ),(23879973629/200000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10883056761671/10000000000000:ℚ),(2723119902909/2500000000000:ℚ)⟩,⟨(28793951189/5000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(10553267162833/10000000000000:ℚ),(10562404471889/10000000000000:ℚ)⟩,⟨(184281287611/5000000000000:ℚ),(388315785531/10000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(15490774581/5000000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(247852393303/10000000000000:ℚ),(262780129767/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(3/16:ℝ),(7/32:ℝ),(1:ℝ),(207/500:ℝ),(89780533781/2500000000000:ℝ),(945219466219/2500000000000:ℝ),(2019234902617/5000000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1951731070647/5000000000000:ℚ),(780692428259/2000000000000:ℚ)⟩) (x:=(57789062500000/82234093561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(4038469805233/10000000000000:ℚ),(2019234902617/5000000000000:ℚ)⟩) (x:=(57789062500000/82234093561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R4

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (7/32:ℚ),(43/100:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(10883056761671/10000000000000:ℚ),(2723119902909/2500000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(10553267162833/10000000000000:ℚ),(10562404471889/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1218523040691/10000000000000:ℚ),(1244768306407/10000000000000:ℚ)⟩,⟨(899362071011/2000000000000:ℚ),(4533341899881/10000000000000:ℚ)⟩,⟨(2599515820141/10000000000000:ℚ),(1327752860167/5000000000000:ℚ)⟩,⟨(5995747140073/10000000000000:ℚ),(1511113966627/2500000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3758696630293/10000000000000:ℚ),(3796116082983/10000000000000:ℚ)⟩,⟨(1587917002823/10000000000000:ℚ),(323555213349/2000000000000:ℚ)⟩,⟨(1069140374839/2000000000000:ℚ),(2699460325677/5000000000000:ℚ)⟩,⟨(192474788221/625000000000:ℚ),(1568752549571/5000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5321691015737/10000000000000:ℚ),(5355784028571/10000000000000:ℚ)⟩,⟨(909313663839/10000000000000:ℚ),(931655651943/10000000000000:ℚ)⟩,⟨(208693765323/312500000000:ℚ),(6720983878991/10000000000000:ℚ)⟩,⟨(2155410166137/10000000000000:ℚ),(2208368952753/10000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(452373064487/10000000000000:ℚ),(233387792581/5000000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(1378660767963/10000000000000:ℚ),(1422554164301/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10883056761671/10000000000000:ℚ),(2723119902909/2500000000000:ℚ)⟩,⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(10553267162833/10000000000000:ℚ),(10562404471889/10000000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(13931815109/10000000000000:ℚ),(186136277/125000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(14860602783/1000000000000:ℚ),(79418144849/5000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(7/32:ℝ),(1/4:ℝ),(1:ℝ),(43/100:ℝ),(89780533781/2500000000000:ℝ),(985219466219/2500000000000:ℝ),(907592603419/2500000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(87375386149/250000000000:ℚ),(3495015445961/10000000000000:ℚ)⟩) (x:=(57789062500000/85714093561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(145214816547/400000000000:ℚ),(907592603419/2500000000000:ℚ)⟩) (x:=(57789062500000/85714093561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R5

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (1/4:ℚ),(89/200:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(11814207149723/10000000000000:ℚ),(591718417673/500000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(5559626893987/5000000000000:ℚ),(11138229038551/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1218523040691/10000000000000:ℚ),(1244768306407/10000000000000:ℚ)⟩,⟨(629603764509/1250000000000:ℚ),(2535961101983/5000000000000:ℚ)⟩,⟨(2599515820141/10000000000000:ℚ),(1327752860167/5000000000000:ℚ)⟩,⟨(1611785637143/2500000000000:ℚ),(1623015105269/2500000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(2902160399093/10000000000000:ℚ),(587747341213/2000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(906040319717/2000000000000:ℚ),(2293648160831/5000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3758696630293/10000000000000:ℚ),(3796116082983/10000000000000:ℚ)⟩,⟨(373981648081/2000000000000:ℚ),(1901919772913/10000000000000:ℚ)⟩,⟨(1069140374839/2000000000000:ℚ),(2699460325677/5000000000000:ℚ)⟩,⟨(683852156491/2000000000000:ℚ),(1738898078091/5000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5321691015737/10000000000000:ℚ),(5355784028571/10000000000000:ℚ)⟩,⟨(554498916701/5000000000000:ℚ),(566982389771/5000000000000:ℚ)⟩,⟨(208693765323/312500000000:ℚ),(6720983878991/10000000000000:ℚ)⟩,⟨(489488698881/2000000000000:ℚ),(2502542961747/10000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(36402936789/625000000000:ℚ),(23978201857/400000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(1620722055303/10000000000000:ℚ),(1668048824833/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10883056761671/10000000000000:ℚ),(2723119902909/2500000000000:ℚ)⟩,⟨(14665376227/1000000000000:ℚ),(30611680039/2000000000000:ℚ)⟩,⟨(10553267162833/10000000000000:ℚ),(10562404471889/10000000000000:ℚ)⟩,⟨(670417198951/10000000000000:ℚ),(139939108749/2000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(282282653/625000000000:ℚ),(4882812501/10000000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(72264359181/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(1/4:ℝ),(9/32:ℝ),(1:ℝ),(89/200:ℝ),(89780533781/2500000000000:ℝ),(1022719466219/2500000000000:ℝ),(412251171399/1250000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(316363470463/1000000000000:ℚ),(3163634704631/10000000000000:ℚ)⟩) (x:=(57789062500000/88976593561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(3298009371191/10000000000000:ℚ),(412251171399/1250000000000:ℚ)⟩) (x:=(57789062500000/88976593561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R6

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (9/32:ℚ),(229/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(6397270076567/5000000000000:ℚ),(6413413719997/5000000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(5848932641433/5000000000000:ℚ),(5863692543997/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1218523040691/10000000000000:ℚ),(1244768306407/10000000000000:ℚ)⟩,⟨(5616658885281/10000000000000:ℚ),(5649555332529/10000000000000:ℚ)⟩,⟨(2599515820141/10000000000000:ℚ),(1327752860167/5000000000000:ℚ)⟩,⟨(6912810935731/10000000000000:ℚ),(1390659774161/2000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(1656364131373/5000000000000:ℚ),(837497140843/2500000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(4930572298041/10000000000000:ℚ),(498602948967/1000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3758696630293/10000000000000:ℚ),(3796116082983/10000000000000:ℚ)⟩,⟨(2182059930957/10000000000000:ℚ),(2215949264467/10000000000000:ℚ)⟩,⟨(1069140374839/2000000000000:ℚ),(2699460325677/5000000000000:ℚ)⟩,⟨(943593483657/2500000000000:ℚ),(3832993322321/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5321691015737/10000000000000:ℚ),(5355784028571/10000000000000:ℚ)⟩,⟨(266947256061/2000000000000:ℚ),(340556942613/2500000000000:ℚ)⟩,⟨(208693765323/312500000000:ℚ),(6720983878991/10000000000000:ℚ)⟩,⟨(551116915739/2000000000000:ℚ),(1406170601757/5000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(183568582793/2500000000000:ℚ),(376972873231/5000000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(1879742287801/10000000000000:ℚ),(1930101110943/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10883056761671/10000000000000:ℚ),(2723119902909/2500000000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(10553267162833/10000000000000:ℚ),(10562404471889/10000000000000:ℚ)⟩,⟨(850084461577/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(329211669/5000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(21069546831/10000000000000:ℚ),(4645340293/2000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(9/32:ℝ),(5/16:ℝ),(1:ℝ),(229/500:ℝ),(89780533781/2500000000000:ℝ),(1055219466219/2500000000000:ℝ),(760801491909/2500000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(2910424062877/10000000000000:ℚ),(1455212031439/5000000000000:ℚ)⟩) (x:=(57789062500000/91804093561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(608641193527/2000000000000:ℚ),(760801491909/2500000000000:ℚ)⟩) (x:=(57789062500000/91804093561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R7

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (5/16:ℚ),(481/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(13825136780259/10000000000000:ℚ),(3467752632529/2500000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(12289010471341/10000000000000:ℚ),(12329787137881/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1218523040691/10000000000000:ℚ),(1244768306407/10000000000000:ℚ)⟩,⟨(6237530378689/10000000000000:ℚ),(6267407183753/10000000000000:ℚ)⟩,⟨(2599515820141/10000000000000:ℚ),(1327752860167/5000000000000:ℚ)⟩,⟨(1478525719393/2000000000000:ℚ),(1857009535927/2500000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(3758696630293/10000000000000:ℚ),(3796116082983/10000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(1069140374839/2000000000000:ℚ),(2699460325677/5000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3758696630293/10000000000000:ℚ),(3796116082983/10000000000000:ℚ)⟩,⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(1069140374839/2000000000000:ℚ),(2699460325677/5000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5321691015737/10000000000000:ℚ),(5355784028571/10000000000000:ℚ)⟩,⟨(1587917002823/10000000000000:ℚ),(323555213349/2000000000000:ℚ)⟩,⟨(208693765323/312500000000:ℚ),(6720983878991/10000000000000:ℚ)⟩,⟨(192474788221/625000000000:ℚ),(1568752549571/5000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(909313663839/10000000000000:ℚ),(931655651943/10000000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(2155410166137/10000000000000:ℚ),(2208368952753/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10883056761671/10000000000000:ℚ),(2723119902909/2500000000000:ℚ)⟩,⟨(5895765259/200000000000:ℚ),(61099049801/2000000000000:ℚ)⟩,⟨(10553267162833/10000000000000:ℚ),(10562404471889/10000000000000:ℚ)⟩,⟨(1048136046047/10000000000000:ℚ),(217241065959/2000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(0:ℚ),(1/10000000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(0:ℚ),(1/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(5/16:ℝ),(3/8:ℝ),(1:ℝ),(481/1000:ℝ),(89780533781/2500000000000:ℝ),(1112719466219/2500000000000:ℝ),(531049046611/2000000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(631609379049/2500000000000:ℚ),(2526437516197/10000000000000:ℚ)⟩) (x:=(57789062500000/96806593561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1327622616527/5000000000000:ℚ),(531049046611/2000000000000:ℚ)⟩) (x:=(57789062500000/96806593561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R8

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (3/8:ℚ),(517/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(16041406723229/10000000000000:ℚ),(3223825428157/2000000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(1688569128761/1250000000000:ℚ),(6787000901383/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1218523040691/10000000000000:ℚ),(1244768306407/10000000000000:ℚ)⟩,⟨(7607284428723/10000000000000:ℚ),(7628375345123/10000000000000:ℚ)⟩,⟨(2599515820141/10000000000000:ℚ),(1327752860167/5000000000000:ℚ)⟩,⟨(8394244886867/10000000000000:ℚ),(1683503524441/2000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(595240205039/1250000000000:ℚ),(4797823768579/10000000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(3109826377347/5000000000000:ℚ),(1566636332597/2500000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3758696630293/10000000000000:ℚ),(3796116082983/10000000000000:ℚ)⟩,⟨(1656364131373/5000000000000:ℚ),(837497140843/2500000000000:ℚ)⟩,⟨(1069140374839/2000000000000:ℚ),(2699460325677/5000000000000:ℚ)⟩,⟨(4930572298041/10000000000000:ℚ),(498602948967/1000000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5321691015737/10000000000000:ℚ),(5355784028571/10000000000000:ℚ)⟩,⟨(2182059930957/10000000000000:ℚ),(2215949264467/10000000000000:ℚ)⟩,⟨(208693765323/312500000000:ℚ),(6720983878991/10000000000000:ℚ)⟩,⟨(943593483657/2500000000000:ℚ),(3832993322321/10000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(266947256061/2000000000000:ℚ),(340556942613/2500000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(551116915739/2000000000000:ℚ),(1406170601757/5000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10883056761671/10000000000000:ℚ),(2723119902909/2500000000000:ℚ)⟩,⟨(257391543527/5000000000000:ℚ),(265239040473/5000000000000:ℚ)⟩,⟨(10553267162833/10000000000000:ℚ),(10562404471889/10000000000000:ℚ)⟩,⟨(299510159741/2000000000000:ℚ),(6172835851/40000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(282282653/625000000000:ℚ),(4882812501/10000000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(72264359181/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(3/8:ℝ),(1/2:ℝ),(1:ℝ),(517/1000:ℝ),(89780533781/2500000000000:ℝ),(1202719466219/2500000000000:ℝ),(108706122371/500000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(51330105721/250000000000:ℚ),(2053204228841/10000000000000:ℚ)⟩) (x:=(57789062500000/104636593561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2174122447419/10000000000000:ℚ),(108706122371/500000000000:ℚ)⟩) (x:=(57789062500000/104636593561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R9

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P0R10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨11,4,889,320,
  (1/2:ℚ),(599/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1218523040691/10000000000000:ℚ),(1244768306407/10000000000000:ℚ)⟩,⟨(10883056761671/10000000000000:ℚ),(2723119902909/2500000000000:ℚ)⟩,⟨(2599515820141/10000000000000:ℚ),(1327752860167/5000000000000:ℚ)⟩,⟨(10553267162833/10000000000000:ℚ),(10562404471889/10000000000000:ℚ)⟩,⟨(1372903625953/5000000000000:ℚ),(2745807251907/10000000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3103099452317/10000000000000:ℚ),(3140079330321/10000000000000:ℚ)⟩,⟨(6237530378689/10000000000000:ℚ),(6267407183753/10000000000000:ℚ)⟩,⟨(4728532498769/10000000000000:ℚ),(239244139453/500000000000:ℚ)⟩,⟨(1478525719393/2000000000000:ℚ),(1857009535927/2500000000000:ℚ)⟩,⟨(514825040191/5000000000000:ℚ),(1029650080383/10000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5321691015737/10000000000000:ℚ),(5355784028571/10000000000000:ℚ)⟩,⟨(3758696630293/10000000000000:ℚ),(3796116082983/10000000000000:ℚ)⟩,⟨(208693765323/312500000000:ℚ),(6720983878991/10000000000000:ℚ)⟩,⟨(1069140374839/2000000000000:ℚ),(2699460325677/5000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(220970869121/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(453029111507/625000000000:ℚ),(1454423624629/2000000000000:ℚ)⟩,⟨(1262852491807/5000000000000:ℚ),(512227318093/2000000000000:ℚ)⟩,⟨(2034657062207/2500000000000:ℚ),(326607410443/400000000000:ℚ)⟩,⟨(4144746639777/10000000000000:ℚ),(2101445407561/5000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(6067434149/1000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩⟩)) (.split (1/32:ℚ) (.tangent ⟨⟨(9571923603739/10000000000000:ℚ),(9576164163503/10000000000000:ℚ)⟩,⟨(1587917002823/10000000000000:ℚ),(323555213349/2000000000000:ℚ)⟩,⟨(9723858899037/10000000000000:ℚ),(9728166769273/10000000000000:ℚ)⟩,⟨(192474788221/625000000000:ℚ),(1568752549571/5000000000000:ℚ)⟩,⟨(1/2048:ℚ),(4882812501/10000000000000:ℚ)⟩,⟨(36291721/500000000000:ℚ),(725834421/10000000000000:ℚ)⟩⟩) (.cell (10883056761671/10000000000000:ℚ) (327774844473/5000000000000:ℚ) (32847516221/10000000000000:ℚ)))) (.tangent ⟨⟨(5280962904957/2500000000000:ℚ),(1330376818229/625000000000:ℚ)⟩,⟨(95566715237/10000000000000:ℚ),(25043412491/2500000000000:ℚ)⟩,⟨(4023590784729/2500000000000:ℚ),(16217926926983/10000000000000:ℚ)⟩,⟨(127422286983/2500000000000:ℚ),(267129733237/5000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(32847516221/10000000000000:ℚ)⟩,⟨(1486508893753/10000000000000:ℚ),(743254446877/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(11/4:ℝ),(889/320:ℝ),(13/100:ℝ),(47/100:ℝ),(1/2:ℝ),(1:ℝ),(1:ℝ),(599/1000:ℝ),(89780533781/2500000000000:ℝ),(1407719466219/2500000000000:ℝ),(362694298889/2500000000000:ℝ),(159688885605207/142250000000000000:ℝ),(10059875847621/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(359122135123/10000000000000:ℚ),(89780533781/2500000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(168682784099/1250000000000:ℚ),(1349462272793/10000000000000:ℚ)⟩) (x:=(57789062500000/122471593561053:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(290155439111/2000000000000:ℚ),(362694298889/2500000000000:ℚ)⟩) (x:=(57789062500000/122471593561053:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10059875847621/5000000000000:ℚ),(20119751695243/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=7) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (583124158847/1000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(583124158847/1000000000000:ℚ),(5831241588471/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=249) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P0R10

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P1R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(889/320:ℝ),(449/160:ℝ),(13/100:ℝ),(47/100:ℝ),(0:ℝ),(1/16:ℝ),(1:ℝ),(1429665952807/5000000000000:ℝ),(340426102203/10000000000000:ℝ),(2518905803411/10000000000000:ℝ),(1194215806651/1000000000000:ℝ),(54227119800027/28900000000000000:ℝ),(4040257698441/2000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(170213051101/5000000000000:ℚ),(340426102203/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=569) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(11942158066509/10000000000000:ℚ),(1194215806651/1000000000000:ℚ)⟩) (x:=(234812500000000/219144804896757:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(11868446591649/10000000000000:ℚ),(237368931833/200000000000:ℚ)⟩) (x:=(234812500000000/219144804896757:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(4040257698441/2000000000000:ℚ),(10100644246103/5000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=569) (d:=889) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(1429665952807/5000000000000:ℚ),(571866381123/2000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=289) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num; exact lb)


end HlawkaDualTwoLightRatio130P1R0

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P1R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨889,320,449,160,
  (1/16:ℚ),(299/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(651725027/500000000000:ℚ),(1393181511/1000000000000:ℚ)⟩,⟨(4573794321853/5000000000000:ℚ),(9155760467511/10000000000000:ℚ)⟩,⟨(139034672427/10000000000000:ℚ),(148606027831/10000000000000:ℚ)⟩,⟨(4721336074171/5000000000000:ℚ),(4725553789683/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5616658885281/10000000000000:ℚ),(2808329442641/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(284456534943/10000000000000:ℚ),(294788262951/10000000000000:ℚ)⟩,⟨(2500990413293/5000000000000:ℚ),(5036830116073/10000000000000:ℚ)⟩,⟨(1011401013131/10000000000000:ℚ),(32754251439/312500000000:ℚ)⟩,⟨(6402535458031/10000000000000:ℚ),(6447142548573/10000000000000:ℚ)⟩,⟨(5616658885281/10000000000000:ℚ),(2808329442641/5000000000000:ℚ)⟩,⟨(2709749676949/10000000000000:ℚ),(54194993539/200000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(887507457847/10000000000000:ℚ),(5683210399/62500000000:ℚ)⟩,⟨(2866039330671/10000000000000:ℚ),(1451080199547/5000000000000:ℚ)⟩,⟨(525930345391/2500000000000:ℚ),(1077705083069/5000000000000:ℚ)⟩,⟨(4473817491779/10000000000000:ℚ),(2265100799293/5000000000000:ℚ)⟩,⟨(2709749676949/10000000000000:ℚ),(54194993539/200000000000:ℚ)⟩,⟨(1725226522899/10000000000000:ℚ),(17252265229/100000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1558609043419/10000000000000:ℚ),(198489625353/1250000000000:ℚ)⟩,⟨(919217749701/5000000000000:ℚ),(934954120203/5000000000000:ℚ)⟩,⟨(3022756932691/10000000000000:ℚ),(3079596611537/10000000000000:ℚ)⟩,⟨(1680855313739/5000000000000:ℚ),(427407597807/1250000000000:ℚ)⟩,⟨(1725226522899/10000000000000:ℚ),(17252265229/100000000000:ℚ)⟩,⟨(1005986529939/10000000000000:ℚ),(50299326497/500000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.tangent ⟨⟨(2490763549279/10000000000000:ℚ),(505140996723/2000000000000:ℚ)⟩,⟨(1084580594283/10000000000000:ℚ),(1108997833403/10000000000000:ℚ)⟩,⟨(4087406850099/10000000000000:ℚ),(2072373319889/5000000000000:ℚ)⟩,⟨(239355717359/1000000000000:ℚ),(1223721747203/5000000000000:ℚ)⟩,⟨(1005986529939/10000000000000:ℚ),(50299326497/500000000000:ℚ)⟩,⟨(257391543527/5000000000000:ℚ),(102956617411/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(116301438511/312500000000:ℚ),(1879348315147/5000000000000:ℚ)⟩,⟨(282960746249/5000000000000:ℚ),(4659575909/80000000000:ℚ)⟩,⟨(661625961307/1250000000000:ℚ),(1336425468549/2500000000000:ℚ)⟩,⟨(787369033041/5000000000000:ℚ),(202590256913/1250000000000:ℚ)⟩,⟨(257391543527/5000000000000:ℚ),(102956617411/2000000000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(42504223079/2000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(8460504043/16000000000:ℚ),(2660845507869/5000000000000:ℚ)⟩,⟨(48460147233/2000000000000:ℚ),(251505316247/10000000000000:ℚ)⟩,⟨(6635689445491/10000000000000:ℚ),(6678200490337/10000000000000:ℚ)⟩,⟨(912191006739/10000000000000:ℚ),(946843543517/10000000000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(42504223079/2000000000000:ℚ)⟩,⟨(28793951189/5000000000000:ℚ),(57587902379/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(7224890373581/10000000000000:ℚ),(7248465784113/10000000000000:ℚ)⟩,⟨(71419313401/10000000000000:ℚ),(75045613657/10000000000000:ℚ)⟩,⟨(4056078806221/5000000000000:ℚ),(8138628248829/10000000000000:ℚ)⟩,⟨(4155305507/100000000000:ℚ),(436629024913/10000000000000:ℚ)⟩,⟨(28793951189/5000000000000:ℚ),(57587902379/10000000000000:ℚ)⟩,⟨(282282653/625000000000:ℚ),(4516522449/10000000000000:ℚ)⟩⟩)) (.cell (8343425538323/10000000000000:ℚ) (0:ℚ) (30981549163/10000000000000:ℚ))) (.tangent ⟨⟨(21286029091663/10000000000000:ℚ),(10724725837069/5000000000000:ℚ)⟩,⟨(204394473661/10000000000000:ℚ),(42504223079/2000000000000:ℚ)⟩,⟨(8108963463491/5000000000000:ℚ),(4085609842693/2500000000000:ℚ)⟩,⟨(408788947323/5000000000000:ℚ),(425042230789/5000000000000:ℚ)⟩,⟨(15490774581/5000000000000:ℚ),(30981549163/10000000000000:ℚ)⟩,⟨(1457810397117/10000000000000:ℚ),(728905198559/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(889/320:ℝ),(449/160:ℝ),(13/100:ℝ),(47/100:ℝ),(1/16:ℝ),(1/8:ℝ),(1:ℝ),(299/1000:ℝ),(340426102203/10000000000000:ℝ),(2649573897797/10000000000000:ℝ),(2621614843423/2500000000000:ℝ),(54227119800027/28900000000000000:ℝ),(4040257698441/2000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(170213051101/5000000000000:ℚ),(340426102203/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=569) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(10486459373691/10000000000000:ℚ),(2621614843423/2500000000000:ℚ)⟩) (x:=(234812500000000/230512929108339:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10469098033951/10000000000000:ℚ),(327159313561/312500000000:ℚ)⟩) (x:=(234812500000000/230512929108339:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(4040257698441/2000000000000:ℚ),(10100644246103/5000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=569) (d:=889) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1429665952807/2500000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1429665952807/2500000000000:ℚ),(5718663811229/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=129) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P1R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P1R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨889,320,449,160,
  (1/8:ℚ),(369/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(651725027/500000000000:ℚ),(1393181511/1000000000000:ℚ)⟩,⟨(2178495922327/2000000000000:ℚ),(5450955310081/5000000000000:ℚ)⟩,⟨(139034672427/10000000000000:ℚ),(148606027831/10000000000000:ℚ)⟩,⟨(660150279493/625000000000:ℚ),(5285774846139/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5616658885281/10000000000000:ℚ),(2808329442641/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(284456534943/10000000000000:ℚ),(294788262951/10000000000000:ℚ)⟩,⟨(3103897998357/5000000000000:ℚ),(623753037869/1000000000000:ℚ)⟩,⟨(1011401013131/10000000000000:ℚ),(32754251439/312500000000:ℚ)⟩,⟨(7357387847957/10000000000000:ℚ),(3696314298483/5000000000000:ℚ)⟩,⟨(5616658885281/10000000000000:ℚ),(2808329442641/5000000000000:ℚ)⟩,⟨(2709749676949/10000000000000:ℚ),(54194993539/200000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.tangent ⟨⟨(74551946387/625000000000:ℚ),(304630760173/2500000000000:ℚ)⟩,⟨(3066555076489/10000000000000:ℚ),(1551549726159/5000000000000:ℚ)⟩,⟨(636176609169/2500000000000:ℚ),(1299757910071/5000000000000:ℚ)⟩,⟨(4672845830841/10000000000000:ℚ),(472853249877/1000000000000:ℚ)⟩,⟨(2709749676949/10000000000000:ℚ),(54194993539/200000000000:ℚ)⟩,⟨(1005986529939/10000000000000:ℚ),(50299326497/500000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2490763549279/10000000000000:ℚ),(505140996723/2000000000000:ℚ)⟩,⟨(1558609043419/10000000000000:ℚ),(198489625353/1250000000000:ℚ)⟩,⟨(4087406850099/10000000000000:ℚ),(2072373319889/5000000000000:ℚ)⟩,⟨(3022756932691/10000000000000:ℚ),(3079596611537/10000000000000:ℚ)⟩,⟨(1005986529939/10000000000000:ℚ),(50299326497/500000000000:ℚ)⟩,⟨(257391543527/5000000000000:ℚ),(102956617411/2000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(845975788757/2500000000000:ℚ),(1710425769647/5000000000000:ℚ)⟩,⟨(1032917977987/10000000000000:ℚ),(264172219581/2500000000000:ℚ)⟩,⟨(4978616136133/10000000000000:ℚ),(629122122169/1250000000000:ℚ)⟩,⟨(1159767554231/5000000000000:ℚ),(593228843971/2500000000000:ℚ)⟩,⟨(257391543527/5000000000000:ℚ),(102956617411/2000000000000:ℚ)⟩,⟨(171282743957/5000000000000:ℚ),(68513097583/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4080348871703/10000000000000:ℚ),(4117171847871/10000000000000:ℚ)⟩,⟨(377990455433/5000000000000:ℚ),(775801649299/10000000000000:ℚ)⟩,⟨(5615964038473/10000000000000:ℚ),(5666645123951/10000000000000:ℚ)⟩,⟨(474340963681/2500000000000:ℚ),(194711002177/1000000000000:ℚ)⟩,⟨(171282743957/5000000000000:ℚ),(68513097583/2000000000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(42504223079/2000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(8460504043/16000000000:ℚ),(2660845507869/5000000000000:ℚ)⟩,⟨(219207469263/5000000000000:ℚ),(56546633061/1250000000000:ℚ)⟩,⟨(6635689445491/10000000000000:ℚ),(6678200490337/10000000000000:ℚ)⟩,⟨(668060858707/5000000000000:ℚ),(344665191991/2500000000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(42504223079/2000000000000:ℚ)⟩,⟨(28793951189/5000000000000:ℚ),(57587902379/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(7224890373581/10000000000000:ℚ),(7248465784113/10000000000000:ℚ)⟩,⟨(21316875893/1250000000000:ℚ),(35527511157/2000000000000:ℚ)⟩,⟨(4056078806221/5000000000000:ℚ),(8138628248829/10000000000000:ℚ)⟩,⟨(727616030481/10000000000000:ℚ),(151584047603/2000000000000:ℚ)⟩,⟨(28793951189/5000000000000:ℚ),(57587902379/10000000000000:ℚ)⟩,⟨(282282653/625000000000:ℚ),(4516522449/10000000000000:ℚ)⟩⟩)) (.cell (8343425538323/10000000000000:ℚ) (0:ℚ) (30981549163/10000000000000:ℚ))) (.tangent ⟨⟨(21286029091663/10000000000000:ℚ),(10724725837069/5000000000000:ℚ)⟩,⟨(91171651073/10000000000000:ℚ),(47783357619/5000000000000:ℚ)⟩,⟨(8108963463491/5000000000000:ℚ),(4085609842693/2500000000000:ℚ)⟩,⟨(19449952229/400000000000:ℚ),(509689147933/10000000000000:ℚ)⟩,⟨(15490774581/5000000000000:ℚ),(30981549163/10000000000000:ℚ)⟩,⟨(1457810397117/10000000000000:ℚ),(728905198559/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(889/320:ℝ),(449/160:ℝ),(13/100:ℝ),(47/100:ℝ),(1/8:ℝ),(1/4:ℝ),(1:ℝ),(369/1000:ℝ),(340426102203/10000000000000:ℝ),(3349573897797/10000000000000:ℝ),(1170519290591/2000000000000:ℝ),(54227119800027/28900000000000000:ℝ),(4040257698441/2000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(170213051101/5000000000000:ℚ),(340426102203/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=569) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(574036479481/1000000000000:ℚ),(5740364794811/10000000000000:ℚ)⟩) (x:=(234812500000000/291412929108339:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2926298226477/5000000000000:ℚ),(1170519290591/2000000000000:ℚ)⟩) (x:=(234812500000000/291412929108339:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(4040257698441/2000000000000:ℚ),(10100644246103/5000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=569) (d:=889) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1429665952807/2500000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1429665952807/2500000000000:ℚ),(5718663811229/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=129) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P1R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P1R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨889,320,449,160,
  (1/4:ℚ),(223/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(91171651073/10000000000000:ℚ),(47783357619/5000000000000:ℚ)⟩,⟨(11834368353459/10000000000000:ℚ),(11854563962733/10000000000000:ℚ)⟩,⟨(19449952229/400000000000:ℚ),(509689147933/10000000000000:ℚ)⟩,⟨(222764580771/200000000000:ℚ),(1394654583851/1250000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2709749676949/10000000000000:ℚ),(54194993539/200000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(74551946387/625000000000:ℚ),(304630760173/2500000000000:ℚ)⟩,⟨(2500990413293/5000000000000:ℚ),(5036830116073/10000000000000:ℚ)⟩,⟨(636176609169/2500000000000:ℚ),(1299757910071/5000000000000:ℚ)⟩,⟨(6402535458031/10000000000000:ℚ),(6447142548573/10000000000000:ℚ)⟩,⟨(2709749676949/10000000000000:ℚ),(54194993539/200000000000:ℚ)⟩,⟨(1005986529939/10000000000000:ℚ),(50299326497/500000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2490763549279/10000000000000:ℚ),(505140996723/2000000000000:ℚ)⟩,⟨(2866039330671/10000000000000:ℚ),(1451080199547/5000000000000:ℚ)⟩,⟨(4087406850099/10000000000000:ℚ),(2072373319889/5000000000000:ℚ)⟩,⟨(4473817491779/10000000000000:ℚ),(2265100799293/5000000000000:ℚ)⟩,⟨(1005986529939/10000000000000:ℚ),(50299326497/500000000000:ℚ)⟩,⟨(257391543527/5000000000000:ℚ),(102956617411/2000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(845975788757/2500000000000:ℚ),(1710425769647/5000000000000:ℚ)⟩,⟨(2068196500243/10000000000000:ℚ),(1050560646191/5000000000000:ℚ)⟩,⟨(4978616136133/10000000000000:ℚ),(629122122169/1250000000000:ℚ)⟩,⟨(3626426740153/10000000000000:ℚ),(3684157882533/10000000000000:ℚ)⟩,⟨(257391543527/5000000000000:ℚ),(102956617411/2000000000000:ℚ)⟩,⟨(171282743957/5000000000000:ℚ),(68513097583/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4080348871703/10000000000000:ℚ),(4117171847871/10000000000000:ℚ)⟩,⟨(812894980931/5000000000000:ℚ),(413915198023/2500000000000:ℚ)⟩,⟨(5615964038473/10000000000000:ℚ),(5666645123951/10000000000000:ℚ)⟩,⟨(3105986792811/10000000000000:ℚ),(3163053453549/10000000000000:ℚ)⟩,⟨(171282743957/5000000000000:ℚ),(68513097583/2000000000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(42504223079/2000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(4862877030329/10000000000000:ℚ),(4898141510983/10000000000000:ℚ)⟩,⟨(312366089603/2500000000000:ℚ),(637891412089/5000000000000:ℚ)⟩,⟨(3143678080213/5000000000000:ℚ),(6332950640463/10000000000000:ℚ)⟩,⟨(1310913425219/5000000000000:ℚ),(8365789011/31250000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(42504223079/2000000000000:ℚ)⟩,⟨(119365861109/10000000000000:ℚ),(11936586111/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(573593859187/1000000000000:ℚ),(5767981045467/10000000000000:ℚ)⟩,⟨(233601070553/2500000000000:ℚ),(95686881271/1000000000000:ℚ)⟩,⟨(6992382283423/10000000000000:ℚ),(1757860890047/2500000000000:ℚ)⟩,⟨(2174613602239/10000000000000:ℚ),(1113447345699/5000000000000:ℚ)⟩,⟨(119365861109/10000000000000:ℚ),(11936586111/1000000000000:ℚ)⟩,⟨(28793951189/5000000000000:ℚ),(57587902379/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(7224890373581/10000000000000:ℚ),(7248465784113/10000000000000:ℚ)⟩,⟨(282960746249/5000000000000:ℚ),(4659575909/80000000000:ℚ)⟩,⟨(4056078806221/5000000000000:ℚ),(8138628248829/10000000000000:ℚ)⟩,⟨(787369033041/5000000000000:ℚ),(202590256913/1250000000000:ℚ)⟩,⟨(28793951189/5000000000000:ℚ),(57587902379/10000000000000:ℚ)⟩,⟨(282282653/625000000000:ℚ),(4516522449/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(2178495922327/2000000000000:ℚ),(5450955310081/5000000000000:ℚ)⟩,⟨(7025856131/500000000000:ℚ),(146653762271/10000000000000:ℚ)⟩,⟨(660150279493/625000000000:ℚ),(5285774846139/5000000000000:ℚ)⟩,⟨(1003693733/15625000000:ℚ),(83802149869/1250000000000:ℚ)⟩,⟨(282282653/625000000000:ℚ),(4516522449/10000000000000:ℚ)⟩,⟨(15490774581/5000000000000:ℚ),(30981549163/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(21286029091663/10000000000000:ℚ),(10724725837069/5000000000000:ℚ)⟩,⟨(2088855043/5000000000000:ℚ),(4516522449/10000000000000:ℚ)⟩,⟨(8108963463491/5000000000000:ℚ),(4085609842693/2500000000000:ℚ)⟩,⟨(66843361381/10000000000000:ℚ),(36132179591/5000000000000:ℚ)⟩,⟨(15490774581/5000000000000:ℚ),(30981549163/10000000000000:ℚ)⟩,⟨(1457810397117/10000000000000:ℚ),(728905198559/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(889/320:ℝ),(449/160:ℝ),(13/100:ℝ),(47/100:ℝ),(1/4:ℝ),(1/2:ℝ),(1:ℝ),(223/500:ℝ),(340426102203/10000000000000:ℝ),(4119573897797/10000000000000:ℝ),(700588922149/2000000000000:ℝ),(54227119800027/28900000000000000:ℝ),(4040257698441/2000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(170213051101/5000000000000:ℚ),(340426102203/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=569) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(337261682989/1000000000000:ℚ),(3372616829891/10000000000000:ℚ)⟩) (x:=(13812500000000/21082525241667:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(437868076343/1250000000000:ℚ),(700588922149/2000000000000:ℚ)⟩) (x:=(13812500000000/21082525241667:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(4040257698441/2000000000000:ℚ),(10100644246103/5000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=569) (d:=889) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1429665952807/2500000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1429665952807/2500000000000:ℚ),(5718663811229/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=129) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P1R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P1R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨889,320,449,160,
  (1/2:ℚ),(519/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(91171651073/10000000000000:ℚ),(47783357619/5000000000000:ℚ)⟩,⟨(21286029091663/10000000000000:ℚ),(10724725837069/5000000000000:ℚ)⟩,⟨(19449952229/400000000000:ℚ),(509689147933/10000000000000:ℚ)⟩,⟨(8108963463491/5000000000000:ℚ),(4085609842693/2500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2709749676949/10000000000000:ℚ),(54194993539/200000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1989671324163/10000000000000:ℚ),(1011065168467/5000000000000:ℚ)⟩,⟨(8343425538323/10000000000000:ℚ),(835858382613/1000000000000:ℚ)⟩,⟨(3537193465179/10000000000000:ℚ),(359489837677/1000000000000:ℚ)⟩,⟨(1779930781509/2000000000000:ℚ),(278619460871/312500000000:ℚ)⟩,⟨(2709749676949/10000000000000:ℚ),(54194993539/200000000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(42504223079/2000000000000:ℚ)⟩⟩)) (.split (1/8:ℚ) (.tangent ⟨⟨(8343425538323/10000000000000:ℚ),(835858382613/1000000000000:ℚ)⟩,⟨(1989671324163/10000000000000:ℚ),(1011065168467/5000000000000:ℚ)⟩,⟨(1779930781509/2000000000000:ℚ),(278619460871/312500000000:ℚ)⟩,⟨(3537193465179/10000000000000:ℚ),(359489837677/1000000000000:ℚ)⟩,⟨(106260557697/5000000000000:ℚ),(42504223079/2000000000000:ℚ)⟩,⟨(15490774581/5000000000000:ℚ),(30981549163/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(21286029091663/10000000000000:ℚ),(10724725837069/5000000000000:ℚ)⟩,⟨(91171651073/10000000000000:ℚ),(47783357619/5000000000000:ℚ)⟩,⟨(8108963463491/5000000000000:ℚ),(4085609842693/2500000000000:ℚ)⟩,⟨(19449952229/400000000000:ℚ),(509689147933/10000000000000:ℚ)⟩,⟨(15490774581/5000000000000:ℚ),(30981549163/10000000000000:ℚ)⟩,⟨(1457810397117/10000000000000:ℚ),(728905198559/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(889/320:ℝ),(449/160:ℝ),(13/100:ℝ),(47/100:ℝ),(1/2:ℝ),(1:ℝ),(1:ℝ),(519/1000:ℝ),(340426102203/10000000000000:ℝ),(4849573897797/10000000000000:ℝ),(467420917299/2000000000000:ℝ),(54227119800027/28900000000000000:ℝ),(4040257698441/2000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(170213051101/5000000000000:ℚ),(340426102203/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=569) (d:=320) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(277184728147/1250000000000:ℚ),(2217477825177/10000000000000:ℚ)⟩) (x:=(234812500000000/421912929108339:ℚ)) (n:=640) (d:=249) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1168552293247/5000000000000:ℚ),(467420917299/2000000000000:ℚ)⟩) (x:=(234812500000000/421912929108339:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(4040257698441/2000000000000:ℚ),(10100644246103/5000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=569) (d:=889) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1429665952807/2500000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1429665952807/2500000000000:ℚ),(5718663811229/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=129) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P1R4

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P2R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(449/160:ℝ),(229/80:ℝ),(13/100:ℝ),(47/100:ℝ),(0:ℝ),(1/16:ℝ),(1:ℝ),(549998656639/2000000000000:ℝ),(322703391761/10000000000000:ℝ),(1213644945717/5000000000000:ℝ),(14039307822547/10000000000000:ℝ),(1547187082401/596000000000000:ℝ),(162252091823/80000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(4033792397/125000000000:ℚ),(322703391761/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=289) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(7019653911273/5000000000000:ℚ),(14039307822547/10000000000000:ℚ)⟩) (x:=(121062500000000/105587110277379:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(549283035047/400000000000:ℚ),(858254742261/625000000000:ℚ)⟩) (x:=(121062500000000/105587110277379:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(162252091823/80000000000:ℚ),(5070377869469/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=289) (d:=449) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(549998656639/2000000000000:ℚ),(687498320799/2500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=149) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num; exact lb)


end HlawkaDualTwoLightRatio130P2R0

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P2R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨449,160,229,80,
  (1/16:ℚ),(7/25:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(1426191329/1250000000000:ℚ),(13034500541/10000000000000:ℚ)⟩,⟨(9131266870471/10000000000000:ℚ),(9147588643707/10000000000000:ℚ)⟩,⟨(121701660079/10000000000000:ℚ),(34758668107/2500000000000:ℚ)⟩,⟨(9425823866293/10000000000000:ℚ),(9442672148343/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5583953988727/10000000000000:ℚ),(697994248591/1250000000000:ℚ)⟩⟩) (.tangent ⟨⟨(264866705899/10000000000000:ℚ),(8889266717/312500000000:ℚ)⟩,⟨(39464031479/80000000000:ℚ),(5001980826587/10000000000000:ℚ)⟩,⟨(235437071911/2500000000000:ℚ),(252850253283/2500000000000:ℚ)⟩,⟨(39464031479/62500000000:ℚ),(400158466127/625000000000:ℚ)⟩,⟨(5583953988727/10000000000000:ℚ),(697994248591/1250000000000:ℚ)⟩,⟨(2674165605261/10000000000000:ℚ),(1337082802631/5000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(422725653031/5000000000000:ℚ),(110938432231/1250000000000:ℚ)⟩,⟨(1397570157953/5000000000000:ℚ),(179127458167/625000000000:ℚ)⟩,⟨(2004032725481/10000000000000:ℚ),(420744276313/2000000000000:ℚ)⟩,⟨(136348308093/312500000000:ℚ),(223690874589/500000000000:ℚ)⟩,⟨(2674165605261/10000000000000:ℚ),(1337082802631/5000000000000:ℚ)⟩,⟨(1694806648289/10000000000000:ℚ),(169480664829/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1501605939267/10000000000000:ℚ),(77930452171/500000000000:ℚ)⟩,⟨(111066891911/625000000000:ℚ),(1838435499403/10000000000000:ℚ)⟩,⟨(728051364493/2500000000000:ℚ),(755689233173/2500000000000:ℚ)⟩,⟨(3249499923339/10000000000000:ℚ),(3361710627479/10000000000000:ℚ)⟩,⟨(1694806648289/10000000000000:ℚ),(169480664829/1000000000000:ℚ)⟩,⟨(982866818253/10000000000000:ℚ),(491433409127/5000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.tangent ⟨⟨(75697630223/312500000000:ℚ),(15567272183/62500000000:ℚ)⟩,⟨(8298776729/80000000000:ℚ),(271145148571/2500000000000:ℚ)⟩,⟨(3975096069147/10000000000000:ℚ),(40874068501/100000000000:ℚ)⟩,⟨(1144658859173/5000000000000:ℚ),(2393557173591/10000000000000:ℚ)⟩,⟨(982866818253/10000000000000:ℚ),(491433409127/5000000000000:ℚ)⟩,⟨(62444056653/1250000000000:ℚ),(19982098129/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(729727378581/2000000000000:ℚ),(3721646032353/10000000000000:ℚ)⟩,⟨(534263807739/10000000000000:ℚ),(565921492499/10000000000000:ℚ)⟩,⟨(5189172469909/10000000000000:ℚ),(5293007690457/10000000000000:ℚ)⟩,⟨(1486647117189/10000000000000:ℚ),(1574738066083/10000000000000:ℚ)⟩,⟨(62444056653/1250000000000:ℚ),(19982098129/400000000000:ℚ)⟩,⟨(204394473661/10000000000000:ℚ),(102197236831/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(2610354301937/5000000000000:ℚ),(1321953756719/2500000000000:ℚ)⟩,⟨(224889853697/10000000000000:ℚ),(121150368083/5000000000000:ℚ)⟩,⟨(1310295492737/2000000000000:ℚ),(1658922361373/2500000000000:ℚ)⟩,⟨(846644155097/10000000000000:ℚ),(45609550337/500000000000:ℚ)⟩,⟨(204394473661/10000000000000:ℚ),(102197236831/5000000000000:ℚ)⟩,⟨(54658467137/10000000000000:ℚ),(27329233569/5000000000000:ℚ)⟩⟩) (.cell (6148751789531/10000000000000:ℚ) (12997951633/5000000000000:ℚ) (27329233569/5000000000000:ℚ))) (.cell (8313191381501/10000000000000:ℚ) (0:ℚ) (14610790997/5000000000000:ℚ))) (.tangent ⟨⟨(21449451674137/10000000000000:ℚ),(21780070481527/10000000000000:ℚ)⟩,⟨(4726539411/250000000000:ℚ),(102197236831/5000000000000:ℚ)⟩,⟨(16342439370771/10000000000000:ℚ),(16594339414497/10000000000000:ℚ)⟩,⟨(378123152881/5000000000000:ℚ),(817577894647/10000000000000:ℚ)⟩,⟨(29221581993/10000000000000:ℚ),(14610790997/5000000000000:ℚ)⟩,⟨(1429665952807/10000000000000:ℚ),(178708244101/1250000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(449/160:ℝ),(229/80:ℝ),(13/100:ℝ),(47/100:ℝ),(1/16:ℝ),(1/8:ℝ),(1:ℝ),(7/25:ℝ),(322703391761/10000000000000:ℝ),(2477296608239/10000000000000:ℝ),(667338888477/500000000000:ℝ),(1547187082401/596000000000000:ℝ),(162252091823/80000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(4033792397/125000000000:ℚ),(322703391761/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=289) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(13346777769539/10000000000000:ℚ),(667338888477/500000000000:ℚ)⟩) (x:=(242125000000000/215524804916793:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(3274460186749/2500000000000:ℚ),(13097840746997/10000000000000:ℚ)⟩) (x:=(242125000000000/215524804916793:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(162252091823/80000000000:ℚ),(5070377869469/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=289) (d:=449) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5499986566391/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5499986566391/10000000000000:ℚ),(687498320799/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=69) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P2R1

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P2R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨449,160,229,80,
  (1/8:ℚ),(349/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(1426191329/1250000000000:ℚ),(13034500541/10000000000000:ℚ)⟩,⟨(10901910620161/10000000000000:ℚ),(2184159428233/2000000000000:ℚ)⟩,⟨(121701660079/10000000000000:ℚ),(34758668107/2500000000000:ℚ)⟩,⟨(10571549692277/10000000000000:ℚ),(10589863894463/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5583953988727/10000000000000:ℚ),(697994248591/1250000000000:ℚ)⟩⟩) (.tangent ⟨⟨(264866705899/10000000000000:ℚ),(8889266717/312500000000:ℚ)⟩,⟨(6148751789531/10000000000000:ℚ),(1241559199343/2000000000000:ℚ)⟩,⟨(235437071911/2500000000000:ℚ),(252850253283/2500000000000:ℚ)⟩,⟨(7287409528333/10000000000000:ℚ),(3678693923979/5000000000000:ℚ)⟩,⟨(5583953988727/10000000000000:ℚ),(697994248591/1250000000000:ℚ)⟩,⟨(2674165605261/10000000000000:ℚ),(1337082802631/5000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(422725653031/5000000000000:ℚ),(110938432231/1250000000000:ℚ)⟩,⟨(729727378581/2000000000000:ℚ),(3721646032353/10000000000000:ℚ)⟩,⟨(2004032725481/10000000000000:ℚ),(420744276313/2000000000000:ℚ)⟩,⟨(5189172469909/10000000000000:ℚ),(5293007690457/10000000000000:ℚ)⟩,⟨(2674165605261/10000000000000:ℚ),(1337082802631/5000000000000:ℚ)⟩,⟨(1694806648289/10000000000000:ℚ),(169480664829/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1501605939267/10000000000000:ℚ),(77930452171/500000000000:ℚ)⟩,⟨(75697630223/312500000000:ℚ),(15567272183/62500000000:ℚ)⟩,⟨(728051364493/2500000000000:ℚ),(755689233173/2500000000000:ℚ)⟩,⟨(3975096069147/10000000000000:ℚ),(40874068501/100000000000:ℚ)⟩,⟨(1694806648289/10000000000000:ℚ),(169480664829/1000000000000:ℚ)⟩,⟨(982866818253/10000000000000:ℚ),(491433409127/5000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.tangent ⟨⟨(75697630223/312500000000:ℚ),(15567272183/62500000000:ℚ)⟩,⟨(1501605939267/10000000000000:ℚ),(77930452171/500000000000:ℚ)⟩,⟨(3975096069147/10000000000000:ℚ),(40874068501/100000000000:ℚ)⟩,⟨(728051364493/2500000000000:ℚ),(755689233173/2500000000000:ℚ)⟩,⟨(982866818253/10000000000000:ℚ),(491433409127/5000000000000:ℚ)⟩,⟨(62444056653/1250000000000:ℚ),(19982098129/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(729727378581/2000000000000:ℚ),(3721646032353/10000000000000:ℚ)⟩,⟨(422725653031/5000000000000:ℚ),(110938432231/1250000000000:ℚ)⟩,⟨(5189172469909/10000000000000:ℚ),(5293007690457/10000000000000:ℚ)⟩,⟨(2004032725481/10000000000000:ℚ),(420744276313/2000000000000:ℚ)⟩,⟨(62444056653/1250000000000:ℚ),(19982098129/400000000000:ℚ)⟩,⟨(204394473661/10000000000000:ℚ),(102197236831/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(2610354301937/5000000000000:ℚ),(1321953756719/2500000000000:ℚ)⟩,⟨(205888723011/5000000000000:ℚ),(438414938527/10000000000000:ℚ)⟩,⟨(1310295492737/2000000000000:ℚ),(1658922361373/2500000000000:ℚ)⟩,⟨(1254940787877/10000000000000:ℚ),(267224343483/2000000000000:ℚ)⟩,⟨(204394473661/10000000000000:ℚ),(102197236831/5000000000000:ℚ)⟩,⟨(54658467137/10000000000000:ℚ),(27329233569/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(7177969338003/10000000000000:ℚ),(3612445186791/5000000000000:ℚ)⟩,⟨(157170506783/10000000000000:ℚ),(34107001429/2000000000000:ℚ)⟩,⟨(322378973777/400000000000:ℚ),(8112157612443/10000000000000:ℚ)⟩,⟨(670594162277/10000000000000:ℚ),(363808015241/5000000000000:ℚ)⟩,⟨(54658467137/10000000000000:ℚ),(27329233569/5000000000000:ℚ)⟩,⟨(2088855043/5000000000000:ℚ),(4177710087/10000000000000:ℚ)⟩⟩)) (.cell (8313191381501/10000000000000:ℚ) (0:ℚ) (14610790997/5000000000000:ℚ))) (.tangent ⟨⟨(21449451674137/10000000000000:ℚ),(21780070481527/10000000000000:ℚ)⟩,⟨(82978607273/10000000000000:ℚ),(45585825537/5000000000000:ℚ)⟩,⟨(16342439370771/10000000000000:ℚ),(16594339414497/10000000000000:ℚ)⟩,⟨(442552572123/10000000000000:ℚ),(243124402863/5000000000000:ℚ)⟩,⟨(29221581993/10000000000000:ℚ),(14610790997/5000000000000:ℚ)⟩,⟨(1429665952807/10000000000000:ℚ),(178708244101/1250000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(449/160:ℝ),(229/80:ℝ),(13/100:ℝ),(47/100:ℝ),(1/8:ℝ),(1/4:ℝ),(1:ℝ),(349/1000:ℝ),(322703391761/10000000000000:ℝ),(3167296608239/10000000000000:ℝ),(1852228441913/2500000000000:ℝ),(1547187082401/596000000000000:ℝ),(162252091823/80000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(4033792397/125000000000:ℚ),(322703391761/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=289) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(7255505029633/10000000000000:ℚ),(3627752514817/5000000000000:ℚ)⟩) (x:=(242125000000000/275554804916793:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(7408913767651/10000000000000:ℚ),(1852228441913/2500000000000:ℚ)⟩) (x:=(242125000000000/275554804916793:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(162252091823/80000000000:ℚ),(5070377869469/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=289) (d:=449) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5499986566391/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5499986566391/10000000000000:ℚ),(687498320799/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=69) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P2R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P2R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨449,160,229,80,
  (1/4:ℚ),(427/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(82978607273/10000000000000:ℚ),(45585825537/5000000000000:ℚ)⟩,⟨(2963640990683/2500000000000:ℚ),(2973764658211/2500000000000:ℚ)⟩,⟨(442552572123/10000000000000:ℚ),(243124402863/5000000000000:ℚ)⟩,⟨(11157236670807/10000000000000:ℚ),(22390698603/20000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2674165605261/10000000000000:ℚ),(1337082802631/5000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(285765255763/2500000000000:ℚ),(1192831142193/10000000000000:ℚ)⟩,⟨(39464031479/80000000000:ℚ),(5001980826587/10000000000000:ℚ)⟩,⟨(2438530182511/10000000000000:ℚ),(2544706436677/10000000000000:ℚ)⟩,⟨(39464031479/62500000000:ℚ),(400158466127/625000000000:ℚ)⟩,⟨(2674165605261/10000000000000:ℚ),(1337082802631/5000000000000:ℚ)⟩,⟨(982866818253/10000000000000:ℚ),(491433409127/5000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(75697630223/312500000000:ℚ),(15567272183/62500000000:ℚ)⟩,⟨(1397570157953/5000000000000:ℚ),(179127458167/625000000000:ℚ)⟩,⟨(3975096069147/10000000000000:ℚ),(40874068501/100000000000:ℚ)⟩,⟨(136348308093/312500000000:ℚ),(223690874589/500000000000:ℚ)⟩,⟨(982866818253/10000000000000:ℚ),(491433409127/5000000000000:ℚ)⟩,⟨(62444056653/1250000000000:ℚ),(19982098129/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(729727378581/2000000000000:ℚ),(3721646032353/10000000000000:ℚ)⟩,⟨(111066891911/625000000000:ℚ),(1838435499403/10000000000000:ℚ)⟩,⟨(5189172469909/10000000000000:ℚ),(5293007690457/10000000000000:ℚ)⟩,⟨(3249499923339/10000000000000:ℚ),(3361710627479/10000000000000:ℚ)⟩,⟨(62444056653/1250000000000:ℚ),(19982098129/400000000000:ℚ)⟩,⟨(204394473661/10000000000000:ℚ),(102197236831/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(2610354301937/5000000000000:ℚ),(1321953756719/2500000000000:ℚ)⟩,⟨(8298776729/80000000000:ℚ),(271145148571/2500000000000:ℚ)⟩,⟨(1310295492737/2000000000000:ℚ),(1658922361373/2500000000000:ℚ)⟩,⟨(1144658859173/5000000000000:ℚ),(2393557173591/10000000000000:ℚ)⟩,⟨(204394473661/10000000000000:ℚ),(102197236831/5000000000000:ℚ)⟩,⟨(54658467137/10000000000000:ℚ),(27329233569/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(7177969338003/10000000000000:ℚ),(3612445186791/5000000000000:ℚ)⟩,⟨(534263807739/10000000000000:ℚ),(565921492499/10000000000000:ℚ)⟩,⟨(322378973777/400000000000:ℚ),(8112157612443/10000000000000:ℚ)⟩,⟨(1486647117189/10000000000000:ℚ),(1574738066083/10000000000000:ℚ)⟩,⟨(54658467137/10000000000000:ℚ),(27329233569/5000000000000:ℚ)⟩,⟨(2088855043/5000000000000:ℚ),(4177710087/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10901910620161/10000000000000:ℚ),(2184159428233/2000000000000:ℚ)⟩,⟨(32250862619/2500000000000:ℚ),(140517122621/10000000000000:ℚ)⟩,⟨(10571549692277/10000000000000:ℚ),(10589863894463/10000000000000:ℚ)⟩,⟨(14743251483/250000000000:ℚ),(642363989121/10000000000000:ℚ)⟩,⟨(2088855043/5000000000000:ℚ),(4177710087/10000000000000:ℚ)⟩,⟨(29221581993/10000000000000:ℚ),(14610790997/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(21449451674137/10000000000000:ℚ),(21780070481527/10000000000000:ℚ)⟩,⟨(55850437/156250000000:ℚ),(4177710087/10000000000000:ℚ)⟩,⟨(16342439370771/10000000000000:ℚ),(16594339414497/10000000000000:ℚ)⟩,⟨(57190847497/10000000000000:ℚ),(33421680691/5000000000000:ℚ)⟩,⟨(29221581993/10000000000000:ℚ),(14610790997/5000000000000:ℚ)⟩,⟨(1429665952807/10000000000000:ℚ),(178708244101/1250000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(449/160:ℝ),(229/80:ℝ),(13/100:ℝ),(47/100:ℝ),(1/4:ℝ),(1/2:ℝ),(1:ℝ),(427/1000:ℝ),(322703391761/10000000000000:ℝ),(3947296608239/10000000000000:ℝ),(4446802219417/10000000000000:ℝ),(1547187082401/596000000000000:ℝ),(162252091823/80000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(4033792397/125000000000:ℚ),(322703391761/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=289) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(4202357639521/10000000000000:ℚ),(2101178819761/5000000000000:ℚ)⟩) (x:=(242125000000000/343414804916793:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(555850277427/1250000000000:ℚ),(4446802219417/10000000000000:ℚ)⟩) (x:=(242125000000000/343414804916793:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(162252091823/80000000000:ℚ),(5070377869469/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=289) (d:=449) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5499986566391/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5499986566391/10000000000000:ℚ),(687498320799/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=69) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P2R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P2R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨449,160,229,80,
  (1/2:ℚ),(251/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(82978607273/10000000000000:ℚ),(45585825537/5000000000000:ℚ)⟩,⟨(21449451674137/10000000000000:ℚ),(21780070481527/10000000000000:ℚ)⟩,⟨(442552572123/10000000000000:ℚ),(243124402863/5000000000000:ℚ)⟩,⟨(16342439370771/10000000000000:ℚ),(16594339414497/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2674165605261/10000000000000:ℚ),(1337082802631/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1926308020593/10000000000000:ℚ),(497417831041/2500000000000:ℚ)⟩,⟨(8313191381501/10000000000000:ℚ),(2085856384581/2500000000000:ℚ)⟩,⟨(1712273796083/5000000000000:ℚ),(176859673259/500000000000:ℚ)⟩,⟨(2216851035067/2500000000000:ℚ),(4449826953773/5000000000000:ℚ)⟩,⟨(2674165605261/10000000000000:ℚ),(1337082802631/5000000000000:ℚ)⟩,⟨(204394473661/10000000000000:ℚ),(102197236831/5000000000000:ℚ)⟩⟩)) (.split (1/8:ℚ) (.tangent ⟨⟨(8313191381501/10000000000000:ℚ),(2085856384581/2500000000000:ℚ)⟩,⟨(1926308020593/10000000000000:ℚ),(497417831041/2500000000000:ℚ)⟩,⟨(2216851035067/2500000000000:ℚ),(4449826953773/5000000000000:ℚ)⟩,⟨(1712273796083/5000000000000:ℚ),(176859673259/500000000000:ℚ)⟩,⟨(204394473661/10000000000000:ℚ),(102197236831/5000000000000:ℚ)⟩,⟨(29221581993/10000000000000:ℚ),(14610790997/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(21449451674137/10000000000000:ℚ),(21780070481527/10000000000000:ℚ)⟩,⟨(82978607273/10000000000000:ℚ),(45585825537/5000000000000:ℚ)⟩,⟨(16342439370771/10000000000000:ℚ),(16594339414497/10000000000000:ℚ)⟩,⟨(442552572123/10000000000000:ℚ),(243124402863/5000000000000:ℚ)⟩,⟨(29221581993/10000000000000:ℚ),(14610790997/5000000000000:ℚ)⟩,⟨(1429665952807/10000000000000:ℚ),(178708244101/1250000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(449/160:ℝ),(229/80:ℝ),(13/100:ℝ),(47/100:ℝ),(1/2:ℝ),(1:ℝ),(1:ℝ),(251/500:ℝ),(322703391761/10000000000000:ℝ),(4697296608239/10000000000000:ℝ),(2970732371971/10000000000000:ℝ),(1547187082401/596000000000000:ℝ),(162252091823/80000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(4033792397/125000000000:ℚ),(322703391761/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=289) (d:=160) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(2729521789797/10000000000000:ℚ),(1364760894899/5000000000000:ℚ)⟩) (x:=(242125000000000/408664804916793:ℚ)) (n:=320) (d:=129) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(297073237197/1000000000000:ℚ),(2970732371971/10000000000000:ℚ)⟩) (x:=(242125000000000/408664804916793:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(162252091823/80000000000:ℚ),(5070377869469/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=289) (d:=449) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5499986566391/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5499986566391/10000000000000:ℚ),(687498320799/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=69) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P2R4

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P3R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(229/80:ℝ),(119/40:ℝ),(13/100:ℝ),(47/100:ℝ),(0:ℝ),(1/16:ℝ),(1:ℝ),(158981201891/625000000000:ℝ),(289977890163/10000000000000:ℝ),(2253721340093/10000000000000:ℝ),(467148900301/250000000000:ℝ),(7852772077021087867669679/1950312500000000000000000000:ℝ),(5109534655171/2500000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(144988945081/5000000000000:ℚ),(289977890163/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=149) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(18685956012039/10000000000000:ℚ),(467148900301/250000000000:ℚ)⟩) (x:=(256750000000000/196073756588091:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(8692738907323/5000000000000:ℚ),(17385477814647/10000000000000:ℚ)⟩) (x:=(256750000000000/196073756588091:ℚ)) (n:=80) (d:=39) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(5109534655171/2500000000000:ℚ),(4087627724137/2000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=149) (d:=229) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(158981201891/625000000000:ℚ),(2543699230257/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=79) (d:=40) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num; exact lb)


end HlawkaDualTwoLightRatio130P3R0

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P3R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨229,80,119,40,
  (1/16:ℚ),(13/50:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(4371037693/5000000000000:ℚ),(11409530633/10000000000000:ℚ)⟩,⟨(4549355319709/5000000000000:ℚ),(1141408358809/1250000000000:ℚ)⟩,⟨(46624402063/5000000000000:ℚ),(1521270751/125000000000:ℚ)⟩,⟨(4696108717119/5000000000000:ℚ),(4712911933147/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(68988929909/125000000000:ℚ),(5519114392721/10000000000000:ℚ)⟩⟩) (.split (-23/32:ℚ) (.tangent ⟨⟨(5340059111/400000000000:ℚ),(4911578337/312500000000:ℚ)⟩,⟨(5706046275991/10000000000000:ℚ),(2914201017821/5000000000000:ℚ)⟩,⟨(71200788147/1250000000000:ℚ),(335297081139/5000000000000:ℚ)⟩,⟨(3445160015693/5000000000000:ℚ),(3519035191331/5000000000000:ℚ)⟩,⟨(68988929909/125000000000:ℚ),(5519114392721/10000000000000:ℚ)⟩,⟨(971391113943/2500000000000:ℚ),(3885564455773/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(18162974933/500000000000:ℚ),(411777446023/10000000000000:ℚ)⟩,⟨(12472563579/31250000000:ℚ),(1033070479361/2500000000000:ℚ)⟩,⟨(553538283673/5000000000000:ℚ),(627470393939/5000000000000:ℚ)⟩,⟨(2717426618063/5000000000000:ℚ),(175841783721/312500000000:ℚ)⟩,⟨(971391113943/2500000000000:ℚ),(3885564455773/10000000000000:ℚ)⟩,⟨(1302196590711/5000000000000:ℚ),(2604393181423/10000000000000:ℚ)⟩⟩))) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(153444657247/2000000000000:ℚ),(845451306063/10000000000000:ℚ)⟩,⟨(20770004063/78125000000:ℚ),(2795140315907/10000000000000:ℚ)⟩,⟨(1818603345149/10000000000000:ℚ),(1002016362741/5000000000000:ℚ)⟩,⟨(4149948128881/10000000000000:ℚ),(4363145858977/10000000000000:ℚ)⟩,⟨(1302196590711/5000000000000:ℚ),(2604393181423/10000000000000:ℚ)⟩,⟨(204445820897/1250000000000:ℚ),(1635566567177/10000000000000:ℚ)⟩⟩) (.split (-31/64:ℚ) (.tangent ⟨⟨(1896306357/15625000000:ℚ),(1314388602991/10000000000000:ℚ)⟩,⟨(376240761571/2000000000000:ℚ),(2003886636103/10000000000000:ℚ)⟩,⟨(1232900133059/5000000000000:ℚ),(2670503828299/10000000000000:ℚ)⟩,⟨(164927457127/500000000000:ℚ),(1756832119323/5000000000000:ℚ)⟩,⟨(204445820897/1250000000000:ℚ),(1635566567177/10000000000000:ℚ)⟩,⟨(1255546128043/10000000000000:ℚ),(313886532011/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1590839571099/10000000000000:ℚ),(213170447613/1250000000000:ℚ)⟩,⟨(291509608371/2000000000000:ℚ),(97978458401/625000000000:ℚ)⟩,⟨(1475561341309/5000000000000:ℚ),(3163573019647/10000000000000:ℚ)⟩,⟨(556913878679/2000000000000:ℚ),(1497461811979/5000000000000:ℚ)⟩,⟨(1255546128043/10000000000000:ℚ),(313886532011/2500000000000:ℚ)⟩,⟨(938209204107/10000000000000:ℚ),(234552301027/2500000000000:ℚ)⟩⟩))) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(254840009087/1250000000000:ℚ),(433016378997/2000000000000:ℚ)⟩,⟨(1102571086431/10000000000000:ℚ),(1198445018669/10000000000000:ℚ)⟩,⟨(1739707795367/5000000000000:ℚ),(1847536550387/5000000000000:ℚ)⟩,⟨(28919897349/125000000000:ℚ),(62869246881/250000000000:ℚ)⟩,⟨(938209204107/10000000000000:ℚ),(234552301027/2500000000000:ℚ)⟩,⟨(84785798043/1250000000000:ℚ),(135657276869/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(160203975427/625000000000:ℚ),(13493351467/50000000000:ℚ)⟩,⟨(405134610027/5000000000000:ℚ),(178209009443/2000000000000:ℚ)⟩,⟨(4050589403389/10000000000000:ℚ),(852913080383/2000000000000:ℚ)⟩,⟨(942858728791/5000000000000:ℚ),(414740967431/2000000000000:ℚ)⟩,⟨(84785798043/1250000000000:ℚ),(135657276869/2000000000000:ℚ)⟩,⟨(470429717053/10000000000000:ℚ),(235214858527/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(21918045453/62500000000:ℚ),(1824318446453/5000000000000:ℚ)⟩,⟨(476162170897/10000000000000:ℚ),(26713190387/500000000000:ℚ)⟩,⟨(4987573009749/10000000000000:ℚ),(518917246991/1000000000000:ℚ)⟩,⟨(1324972997279/10000000000000:ℚ),(148664711719/1000000000000:ℚ)⟩,⟨(470429717053/10000000000000:ℚ),(235214858527/5000000000000:ℚ)⟩,⟨(4726539411/250000000000:ℚ),(189061576441/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5089039845739/10000000000000:ℚ),(41765668831/80000000000:ℚ)⟩,⟨(96865722659/5000000000000:ℚ),(112444926849/5000000000000:ℚ)⟩,⟨(6386246080927/10000000000000:ℚ),(3275738731843/5000000000000:ℚ)⟩,⟨(364670955893/5000000000000:ℚ),(423322077549/5000000000000:ℚ)⟩,⟨(4726539411/250000000000:ℚ),(189061576441/10000000000000:ℚ)⟩,⟨(9847813611/2000000000000:ℚ),(6154883507/1250000000000:ℚ)⟩⟩) (.cell (3016171397581/5000000000000:ℚ) (20573457733/10000000000000:ℚ) (6154883507/1250000000000:ℚ))) (.cell (8253051350319/10000000000000:ℚ) (0:ℚ) (25995903267/10000000000000:ℚ))) (.tangent ⟨⟨(10890035240763/5000000000000:ℚ),(11228337490663/5000000000000:ℚ)⟩,⟨(3235202887/200000000000:ℚ),(189061576441/10000000000000:ℚ)⟩,⟨(518573106703/312500000000:ℚ),(855492380241/500000000000:ℚ)⟩,⟨(3235202887/50000000000:ℚ),(756246305763/10000000000000:ℚ)⟩,⟨(12997951633/5000000000000:ℚ),(25995903267/10000000000000:ℚ)⟩,⟨(1374996641597/10000000000000:ℚ),(687498320799/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(229/80:ℝ),(119/40:ℝ),(13/100:ℝ),(47/100:ℝ),(1/16:ℝ),(1/8:ℝ),(1:ℝ),(13/50:ℝ),(289977890163/10000000000000:ℝ),(2310022109837/10000000000000:ℝ),(8823417250649/5000000000000:ℝ),(7852772077021087867669679/1950312500000000000000000000:ℝ),(5109534655171/2500000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(144988945081/5000000000000:ℚ),(289977890163/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=149) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(17646834501297/10000000000000:ℚ),(8823417250649/5000000000000:ℚ)⟩) (x:=(19750000000000/15459378735063:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(16527427373503/10000000000000:ℚ),(258241052711/156250000000:ℚ)⟩) (x:=(19750000000000/15459378735063:ℚ)) (n:=80) (d:=39) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(5109534655171/2500000000000:ℚ),(4087627724137/2000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=149) (d:=229) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5087398460513/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5087398460513/10000000000000:ℚ),(2543699230257/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=39) (d:=40) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P3R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P3R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨229,80,119,40,
  (1/8:ℚ),(163/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(4371037693/5000000000000:ℚ),(11409530633/10000000000000:ℚ)⟩,⟨(2730199285291/2500000000000:ℚ),(2191733679429/2000000000000:ℚ)⟩,⟨(46624402063/5000000000000:ℚ),(1521270751/125000000000:ℚ)⟩,⟨(5294931947231/5000000000000:ℚ),(85012700293/80000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(68988929909/125000000000:ℚ),(5519114392721/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(114820724909/5000000000000:ℚ),(2648667059/100000000000:ℚ)⟩,⟨(3016171397581/5000000000000:ℚ),(1537187947383/2500000000000:ℚ)⟩,⟨(816502932689/10000000000000:ℚ),(188349657529/2000000000000:ℚ)⟩,⟨(1429888662557/2000000000000:ℚ),(3643704764167/5000000000000:ℚ)⟩,⟨(68988929909/125000000000:ℚ),(5519114392721/10000000000000:ℚ)⟩,⟨(1302196590711/5000000000000:ℚ),(2604393181423/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(153444657247/2000000000000:ℚ),(845451306063/10000000000000:ℚ)⟩,⟨(21918045453/62500000000:ℚ),(1824318446453/5000000000000:ℚ)⟩,⟨(1818603345149/10000000000000:ℚ),(1002016362741/5000000000000:ℚ)⟩,⟨(4987573009749/10000000000000:ℚ),(518917246991/1000000000000:ℚ)⟩,⟨(1302196590711/5000000000000:ℚ),(2604393181423/10000000000000:ℚ)⟩,⟨(204445820897/1250000000000:ℚ),(1635566567177/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(696888909161/5000000000000:ℚ),(375401484817/2500000000000:ℚ)⟩,⟨(572758828301/2500000000000:ℚ),(2422324167137/10000000000000:ℚ)⟩,⟨(675771063429/2500000000000:ℚ),(2912205457973/10000000000000:ℚ)⟩,⟨(1879823846731/5000000000000:ℚ),(993774017287/2500000000000:ℚ)⟩,⟨(204445820897/1250000000000:ℚ),(1635566567177/10000000000000:ℚ)⟩,⟨(938209204107/10000000000000:ℚ),(234552301027/2500000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(254840009087/1250000000000:ℚ),(433016378997/2000000000000:ℚ)⟩,⟨(1590839571099/10000000000000:ℚ),(213170447613/1250000000000:ℚ)⟩,⟨(1739707795367/5000000000000:ℚ),(1847536550387/5000000000000:ℚ)⟩,⟨(1475561341309/5000000000000:ℚ),(3163573019647/10000000000000:ℚ)⟩,⟨(938209204107/10000000000000:ℚ),(234552301027/2500000000000:ℚ)⟩,⟨(84785798043/1250000000000:ℚ),(135657276869/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(160203975427/625000000000:ℚ),(13493351467/50000000000:ℚ)⟩,⟨(1896306357/15625000000:ℚ),(1314388602991/10000000000000:ℚ)⟩,⟨(4050589403389/10000000000000:ℚ),(852913080383/2000000000000:ℚ)⟩,⟨(1232900133059/5000000000000:ℚ),(2670503828299/10000000000000:ℚ)⟩,⟨(84785798043/1250000000000:ℚ),(135657276869/2000000000000:ℚ)⟩,⟨(470429717053/10000000000000:ℚ),(235214858527/5000000000000:ℚ)⟩⟩)) (.split (-19/64:ℚ) (.tangent ⟨⟨(1585222110423/5000000000000:ℚ),(1655599653517/5000000000000:ℚ)⟩,⟨(450555235143/5000000000000:ℚ),(39478734933/400000000000:ℚ)⟩,⟨(4664561612279/10000000000000:ℚ),(4871649555177/10000000000000:ℚ)⟩,⟨(1011773159619/5000000000000:ℚ),(1108175015663/5000000000000:ℚ)⟩,⟨(470429717053/10000000000000:ℚ),(235214858527/5000000000000:ℚ)⟩,⟨(77300448883/2500000000000:ℚ),(309201795533/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1933112444291/5000000000000:ℚ),(4007687980901/10000000000000:ℚ)⟩,⟨(647249336917/10000000000000:ℚ),(717845679709/10000000000000:ℚ)⟩,⟨(532125576063/1000000000000:ℚ),(1378989412783/2500000000000:ℚ)⟩,⟨(406117231007/2500000000000:ℚ),(360330380403/2000000000000:ℚ)⟩,⟨(77300448883/2500000000000:ℚ),(309201795533/10000000000000:ℚ)⟩,⟨(4726539411/250000000000:ℚ),(189061576441/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5089039845739/10000000000000:ℚ),(41765668831/80000000000:ℚ)⟩,⟨(18162974933/500000000000:ℚ),(411777446023/10000000000000:ℚ)⟩,⟨(6386246080927/10000000000000:ℚ),(3275738731843/5000000000000:ℚ)⟩,⟨(553538283673/5000000000000:ℚ),(627470393939/5000000000000:ℚ)⟩,⟨(4726539411/250000000000:ℚ),(189061576441/10000000000000:ℚ)⟩,⟨(9847813611/2000000000000:ℚ),(6154883507/1250000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1417007890819/2000000000000:ℚ),(1794492334501/2500000000000:ℚ)⟩,⟨(5340059111/400000000000:ℚ),(4911578337/312500000000:ℚ)⟩,⟨(7955132018633/10000000000000:ℚ),(4029737172213/5000000000000:ℚ)⟩,⟨(71200788147/1250000000000:ℚ),(335297081139/5000000000000:ℚ)⟩,⟨(9847813611/2000000000000:ℚ),(6154883507/1250000000000:ℚ)⟩,⟨(55850437/156250000000:ℚ),(3574427969/10000000000000:ℚ)⟩⟩)) (.cell (8253051350319/10000000000000:ℚ) (0:ℚ) (25995903267/10000000000000:ℚ))) (.tangent ⟨⟨(10890035240763/5000000000000:ℚ),(11228337490663/5000000000000:ℚ)⟩,⟨(34367567057/5000000000000:ℚ),(41489303637/5000000000000:ℚ)⟩,⟨(518573106703/312500000000:ℚ),(855492380241/500000000000:ℚ)⟩,⟨(183293690971/5000000000000:ℚ),(110638143031/2500000000000:ℚ)⟩,⟨(12997951633/5000000000000:ℚ),(25995903267/10000000000000:ℚ)⟩,⟨(1374996641597/10000000000000:ℚ),(687498320799/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(229/80:ℝ),(119/40:ℝ),(13/100:ℝ),(47/100:ℝ),(1/8:ℝ),(1/4:ℝ),(1:ℝ),(163/500:ℝ),(289977890163/10000000000000:ℝ),(2970022109837/10000000000000:ℝ),(2467522206373/2500000000000:ℝ),(7852772077021087867669679/1950312500000000000000000000:ℝ),(5109534655171/2500000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(144988945081/5000000000000:ℚ),(289977890163/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=149) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(4926634392221/5000000000000:ℚ),(9853268784443/10000000000000:ℚ)⟩) (x:=(256750000000000/258391923555819:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(9870088825491/10000000000000:ℚ),(2467522206373/2500000000000:ℚ)⟩) (x:=(256750000000000/258391923555819:ℚ)) (n:=80) (d:=39) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(5109534655171/2500000000000:ℚ),(4087627724137/2000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=149) (d:=229) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5087398460513/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5087398460513/10000000000000:ℚ),(2543699230257/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=39) (d:=40) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P3R2

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P3R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨229,80,119,40,
  (1/4:ℚ),(41/100:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(34367567057/5000000000000:ℚ),(41489303637/5000000000000:ℚ)⟩,⟨(11895058632843/10000000000000:ℚ),(2395292685927/2000000000000:ℚ)⟩,⟨(183293690971/5000000000000:ℚ),(110638143031/2500000000000:ℚ)⟩,⟨(11195349301499/10000000000000:ℚ),(11271965580833/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1302196590711/5000000000000:ℚ),(2604393181423/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1049664018353/10000000000000:ℚ),(1143061023053/10000000000000:ℚ)⟩,⟨(4797890591159/10000000000000:ℚ),(1233250983719/2500000000000:ℚ)⟩,⟨(1119641619577/5000000000000:ℚ),(152408136407/625000000000:ℚ)⟩,⟨(6141299956683/10000000000000:ℚ),(6314245036641/10000000000000:ℚ)⟩,⟨(1302196590711/5000000000000:ℚ),(2604393181423/10000000000000:ℚ)⟩,⟨(938209204107/10000000000000:ℚ),(234552301027/2500000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(572758828301/2500000000000:ℚ),(2422324167137/10000000000000:ℚ)⟩,⟨(20770004063/78125000000:ℚ),(2795140315907/10000000000000:ℚ)⟩,⟨(1879823846731/5000000000000:ℚ),(993774017287/2500000000000:ℚ)⟩,⟨(4149948128881/10000000000000:ℚ),(4363145858977/10000000000000:ℚ)⟩,⟨(938209204107/10000000000000:ℚ),(234552301027/2500000000000:ℚ)⟩,⟨(470429717053/10000000000000:ℚ),(235214858527/5000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(1585222110423/5000000000000:ℚ),(1655599653517/5000000000000:ℚ)⟩,⟨(376240761571/2000000000000:ℚ),(2003886636103/10000000000000:ℚ)⟩,⟨(4664561612279/10000000000000:ℚ),(4871649555177/10000000000000:ℚ)⟩,⟨(164927457127/500000000000:ℚ),(1756832119323/5000000000000:ℚ)⟩,⟨(470429717053/10000000000000:ℚ),(235214858527/5000000000000:ℚ)⟩,⟨(77300448883/2500000000000:ℚ),(309201795533/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1933112444291/5000000000000:ℚ),(4007687980901/10000000000000:ℚ)⟩,⟨(291509608371/2000000000000:ℚ),(97978458401/625000000000:ℚ)⟩,⟨(532125576063/1000000000000:ℚ),(1378989412783/2500000000000:ℚ)⟩,⟨(556913878679/2000000000000:ℚ),(1497461811979/5000000000000:ℚ)⟩,⟨(77300448883/2500000000000:ℚ),(309201795533/10000000000000:ℚ)⟩,⟨(4726539411/250000000000:ℚ),(189061576441/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(4656558295107/10000000000000:ℚ),(958621581547/2000000000000:ℚ)⟩,⟨(1102571086431/10000000000000:ℚ),(1198445018669/10000000000000:ℚ)⟩,⟨(752575077997/1250000000000:ℚ),(6197149618081/10000000000000:ℚ)⟩,⟨(28919897349/125000000000:ℚ),(62869246881/250000000000:ℚ)⟩,⟨(4726539411/250000000000:ℚ),(189061576441/10000000000000:ℚ)⟩,⟨(26086311691/2500000000000:ℚ),(20869049353/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5547387518517/10000000000000:ℚ),(56723867053/100000000000:ℚ)⟩,⟨(405134610027/5000000000000:ℚ),(178209009443/2000000000000:ℚ)⟩,⟨(3381264773191/5000000000000:ℚ),(6914909507413/10000000000000:ℚ)⟩,⟨(942858728791/5000000000000:ℚ),(414740967431/2000000000000:ℚ)⟩,⟨(26086311691/2500000000000:ℚ),(20869049353/2000000000000:ℚ)⟩,⟨(9847813611/2000000000000:ℚ),(6154883507/1250000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(1417007890819/2000000000000:ℚ),(1794492334501/2500000000000:ℚ)⟩,⟨(476162170897/10000000000000:ℚ),(26713190387/500000000000:ℚ)⟩,⟨(7955132018633/10000000000000:ℚ),(4029737172213/5000000000000:ℚ)⟩,⟨(1324972997279/10000000000000:ℚ),(148664711719/1000000000000:ℚ)⟩,⟨(9847813611/2000000000000:ℚ),(6154883507/1250000000000:ℚ)⟩,⟨(55850437/156250000000:ℚ),(3574427969/10000000000000:ℚ)⟩⟩)) (.cell (8253051350319/10000000000000:ℚ) (20573457733/10000000000000:ℚ) (25995903267/10000000000000:ℚ))) (.tangent ⟨⟨(10890035240763/5000000000000:ℚ),(11228337490663/5000000000000:ℚ)⟩,⟨(261663443/1000000000000:ℚ),(3574427969/10000000000000:ℚ)⟩,⟨(518573106703/312500000000:ℚ),(855492380241/500000000000:ℚ)⟩,⟨(261663443/62500000000:ℚ),(28595423749/5000000000000:ℚ)⟩,⟨(12997951633/5000000000000:ℚ),(25995903267/10000000000000:ℚ)⟩,⟨(1374996641597/10000000000000:ℚ),(687498320799/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(229/80:ℝ),(119/40:ℝ),(13/100:ℝ),(47/100:ℝ),(1/4:ℝ),(1/2:ℝ),(1:ℝ),(41/100:ℝ),(289977890163/10000000000000:ℝ),(3810022109837/10000000000000:ℝ),(1184318088007/2000000000000:ℝ),(7852772077021087867669679/1950312500000000000000000000:ℝ),(5109534655171/2500000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(144988945081/5000000000000:ℚ),(289977890163/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=149) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(5530398351691/10000000000000:ℚ),(1382599587923/2500000000000:ℚ)⟩) (x:=(256750000000000/331471923555819:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2960795220017/5000000000000:ℚ),(1184318088007/2000000000000:ℚ)⟩) (x:=(256750000000000/331471923555819:ℚ)) (n:=80) (d:=39) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(5109534655171/2500000000000:ℚ),(4087627724137/2000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=149) (d:=229) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5087398460513/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5087398460513/10000000000000:ℚ),(2543699230257/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=39) (d:=40) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P3R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P3R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨229,80,119,40,
  (1/2:ℚ),(493/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(34367567057/5000000000000:ℚ),(41489303637/5000000000000:ℚ)⟩,⟨(10890035240763/5000000000000:ℚ),(11228337490663/5000000000000:ℚ)⟩,⟨(183293690971/5000000000000:ℚ),(110638143031/2500000000000:ℚ)⟩,⟨(518573106703/312500000000:ℚ),(855492380241/500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1302196590711/5000000000000:ℚ),(2604393181423/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1049664018353/10000000000000:ℚ),(1143061023053/10000000000000:ℚ)⟩,⟨(2730199285291/2500000000000:ℚ),(2191733679429/2000000000000:ℚ)⟩,⟨(1119641619577/5000000000000:ℚ),(152408136407/625000000000:ℚ)⟩,⟨(5294931947231/5000000000000:ℚ),(85012700293/80000000000:ℚ)⟩,⟨(1302196590711/5000000000000:ℚ),(2604393181423/10000000000000:ℚ)⟩,⟨(938209204107/10000000000000:ℚ),(234552301027/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1428075671603/5000000000000:ℚ),(2994752376587/10000000000000:ℚ)⟩,⟨(3016171397581/5000000000000:ℚ),(1537187947383/2500000000000:ℚ)⟩,⟨(2176115309109/5000000000000:ℚ),(2281716096447/5000000000000:ℚ)⟩,⟨(1429888662557/2000000000000:ℚ),(3643704764167/5000000000000:ℚ)⟩,⟨(938209204107/10000000000000:ℚ),(234552301027/2500000000000:ℚ)⟩,⟨(4726539411/250000000000:ℚ),(189061576441/10000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(3016171397581/5000000000000:ℚ),(1537187947383/2500000000000:ℚ)⟩,⟨(1428075671603/5000000000000:ℚ),(2994752376587/10000000000000:ℚ)⟩,⟨(1429888662557/2000000000000:ℚ),(3643704764167/5000000000000:ℚ)⟩,⟨(2176115309109/5000000000000:ℚ),(2281716096447/5000000000000:ℚ)⟩,⟨(4726539411/250000000000:ℚ),(189061576441/10000000000000:ℚ)⟩,⟨(55850437/156250000000:ℚ),(3574427969/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2730199285291/2500000000000:ℚ),(2191733679429/2000000000000:ℚ)⟩,⟨(1049664018353/10000000000000:ℚ),(1143061023053/10000000000000:ℚ)⟩,⟨(5294931947231/5000000000000:ℚ),(85012700293/80000000000:ℚ)⟩,⟨(1119641619577/5000000000000:ℚ),(152408136407/625000000000:ℚ)⟩,⟨(55850437/156250000000:ℚ),(3574427969/10000000000000:ℚ)⟩,⟨(12997951633/5000000000000:ℚ),(25995903267/10000000000000:ℚ)⟩⟩)) (.cell (3502386773751/2500000000000:ℚ) (0:ℚ) (687498320799/5000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(229/80:ℝ),(119/40:ℝ),(13/100:ℝ),(47/100:ℝ),(1/2:ℝ),(1:ℝ),(1:ℝ),(493/1000:ℝ),(289977890163/10000000000000:ℝ),(4640022109837/10000000000000:ℝ),(1976213679033/5000000000000:ℝ),(7852772077021087867669679/1950312500000000000000000000:ℝ),(5109534655171/2500000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(144988945081/5000000000000:ℚ),(289977890163/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=149) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(140068642003/400000000000:ℚ),(875429012519/2500000000000:ℚ)⟩) (x:=(256750000000000/403681923555819:ℚ)) (n:=160) (d:=69) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(790485471613/2000000000000:ℚ),(1976213679033/5000000000000:ℚ)⟩) (x:=(256750000000000/403681923555819:ℚ)) (n:=80) (d:=39) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(5109534655171/2500000000000:ℚ),(4087627724137/2000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=149) (d:=229) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5087398460513/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5087398460513/10000000000000:ℚ),(2543699230257/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=39) (d:=40) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P3R4

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P4R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(119/40:ℝ),(247/80:ℝ),(13/100:ℝ),(47/100:ℝ),(0:ℝ),(1/8:ℝ),(1328159208269/1250000000000:ℝ),(1176440286881/5000000000000:ℝ),(234146460379/10000000000000:ℝ),(2630116939766538582326049/12500000000000000000000000:ℝ),(2539630831521/1000000000000:ℝ),(516257072327233191802705767/69722500000000000000000000000:ℝ),(20736925259369/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(10625273666151/10000000000000:ℚ),(1328159208269/1250000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=7) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(117073230189/5000000000000:ℚ),(234146460379/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=79) (d:=40) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(25396308315209/10000000000000:ℚ),(2539630831521/1000000000000:ℚ)⟩) (x:=(360429205143999875000000000/228820173759688856662366263:ℚ)) (n:=80) (d:=39) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(23062042656719/10000000000000:ℚ),(288275533209/125000000000:ℚ)⟩) (x:=(360429205143999875000000000/228820173759688856662366263:ℚ)) (n:=160) (d:=87) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20736925259369/10000000000000:ℚ),(2073692525937/1000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=79) (d:=119) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(1176440286881/5000000000000:ℚ),(2352880573763/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=167) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num; exact lb)


end HlawkaDualTwoLightRatio130P4R0

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P4R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨119,40,247,80,
  (1/8:ℚ),(37/125:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(6698249431/10000000000000:ℚ),(8742075387/10000000000000:ℚ)⟩,⟨(1369833549643/1250000000000:ℚ),(10996670983467/10000000000000:ℚ)⟩,⟨(71447993933/10000000000000:ℚ),(93248804127/10000000000000:ℚ)⟩,⟨(664161721039/625000000000:ℚ),(10663438529423/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5391685165829/10000000000000:ℚ),(539168516583/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(19910088471/1000000000000:ℚ),(229641449819/10000000000000:ℚ)⟩,⟨(369883604469/625000000000:ℚ),(6032342795163/10000000000000:ℚ)⟩,⟨(707914256747/10000000000000:ℚ),(81650293269/1000000000000:ℚ)⟩,⟨(7014089092153/10000000000000:ℚ),(3574721656393/5000000000000:ℚ)⟩,⟨(5391685165829/10000000000000:ℚ),(539168516583/1000000000000:ℚ)⟩,⟨(617565548231/2500000000000:ℚ),(98810487717/400000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(348116779003/5000000000000:ℚ),(191805821559/2500000000000:ℚ)⟩,⟨(674128925561/2000000000000:ℚ),(3506887272481/10000000000000:ℚ)⟩,⟨(412582849189/2500000000000:ℚ),(36372066903/200000000000:ℚ)⟩,⟨(2396902846439/5000000000000:ℚ),(19950292039/40000000000:ℚ)⟩,⟨(617565548231/2500000000000:ℚ),(98810487717/400000000000:ℚ)⟩,⟨(761613020179/5000000000000:ℚ),(1523226040359/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(323423169163/2500000000000:ℚ),(1393777818323/10000000000000:ℚ)⟩,⟨(2166862254671/10000000000000:ℚ),(458207062641/2000000000000:ℚ)⟩,⟨(2508979736539/10000000000000:ℚ),(2703084253717/10000000000000:ℚ)⟩,⟨(3555876520487/10000000000000:ℚ),(3759647693463/10000000000000:ℚ)⟩,⟨(761613020179/5000000000000:ℚ),(1523226040359/10000000000000:ℚ)⟩,⟨(85488898359/1000000000000:ℚ),(854888983591/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.tangent ⟨⟨(2166862254671/10000000000000:ℚ),(458207062641/2000000000000:ℚ)⟩,⟨(323423169163/2500000000000:ℚ),(1393777818323/10000000000000:ℚ)⟩,⟨(3555876520487/10000000000000:ℚ),(3759647693463/10000000000000:ℚ)⟩,⟨(2508979736539/10000000000000:ℚ),(2703084253717/10000000000000:ℚ)⟩,⟨(85488898359/1000000000000:ℚ),(854888983591/10000000000000:ℚ)⟩,⟨(104294657327/2500000000000:ℚ),(417178629309/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(674128925561/2000000000000:ℚ),(3506887272481/10000000000000:ℚ)⟩,⟨(348116779003/5000000000000:ℚ),(191805821559/2500000000000:ℚ)⟩,⟨(2396902846439/5000000000000:ℚ),(19950292039/40000000000:ℚ)⟩,⟨(412582849189/2500000000000:ℚ),(36372066903/200000000000:ℚ)⟩,⟨(104294657327/2500000000000:ℚ),(417178629309/10000000000000:ℚ)⟩,⟨(3235202887/200000000000:ℚ),(161760144351/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(4960691836411/10000000000000:ℚ),(254451992287/500000000000:ℚ)⟩,⟨(160229105117/5000000000000:ℚ),(363259498661/10000000000000:ℚ)⟩,⟨(6225181912359/10000000000000:ℚ),(199570190029/312500000000:ℚ)⟩,⟨(39065381819/400000000000:ℚ),(1107076567347/10000000000000:ℚ)⟩,⟨(3235202887/200000000000:ℚ),(161760144351/10000000000000:ℚ)⟩,⟨(39958996891/10000000000000:ℚ),(9989749223/2500000000000:ℚ)⟩⟩) (.cell (369883604469/625000000000:ℚ) (56936586633/10000000000000:ℚ) (9989749223/2500000000000:ℚ))) (.cell (4096673194759/5000000000000:ℚ) (0:ℚ) (10286728867/5000000000000:ℚ))) (.tangent ⟨⟨(898266999253/400000000000:ℚ),(23154298405263/10000000000000:ℚ)⟩,⟨(56936586633/10000000000000:ℚ),(13747026823/2000000000000:ℚ)⟩,⟨(17109847604819/10000000000000:ℚ),(8820685106767/5000000000000:ℚ)⟩,⟨(303661795377/10000000000000:ℚ),(366587381943/10000000000000:ℚ)⟩,⟨(20573457733/10000000000000:ℚ),(10286728867/5000000000000:ℚ)⟩,⟨(158981201891/1250000000000:ℚ),(1271849615129/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(119/40:ℝ),(247/80:ℝ),(13/100:ℝ),(47/100:ℝ),(1/8:ℝ),(1/4:ℝ),(1328159208269/1250000000000:ℝ),(37/125:ℝ),(234146460379/10000000000000:ℝ),(3389016222564038582326049/12500000000000000000000000:ℝ),(235910546557/156250000000:ℝ),(516257072327233191802705767/69722500000000000000000000000:ℝ),(20736925259369/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(10625273666151/10000000000000:ℚ),(1328159208269/1250000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=7) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(117073230189/5000000000000:ℚ),(234146460379/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=79) (d:=40) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(15098274979647/10000000000000:ℚ),(235910546557/156250000000:ℚ)⟩) (x:=(360429205143999875000000000/294844411363071356662366263:ℚ)) (n:=80) (d:=39) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(14468303385331/10000000000000:ℚ),(3617075846333/2500000000000:ℚ)⟩) (x:=(360429205143999875000000000/294844411363071356662366263:ℚ)) (n:=160) (d:=87) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20736925259369/10000000000000:ℚ),(2073692525937/1000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=79) (d:=119) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (188230445901/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(188230445901/400000000000:ℚ),(2352880573763/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=87) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P4R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P4R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨119,40,247,80,
  (1/4:ℚ),(187/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(56936586633/10000000000000:ℚ),(13747026823/2000000000000:ℚ)⟩,⟨(5988231714817/5000000000000:ℚ),(1507303165843/1250000000000:ℚ)⟩,⟨(303661795377/10000000000000:ℚ),(366587381943/10000000000000:ℚ)⟩,⟨(352248924401/312500000000:ℚ),(11349106189877/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(617565548231/2500000000000:ℚ),(98810487717/400000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(9638982777/100000000000:ℚ),(524832009177/5000000000000:ℚ)⟩,⟨(4666477957171/10000000000000:ℚ),(119947264779/250000000000:ℚ)⟩,⟨(3212994259/15625000000:ℚ),(447856647831/2000000000000:ℚ)⟩,⟨(2986545892589/5000000000000:ℚ),(1535324989171/2500000000000:ℚ)⟩,⟨(617565548231/2500000000000:ℚ),(98810487717/400000000000:ℚ)⟩,⟨(85488898359/1000000000000:ℚ),(854888983591/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2166862254671/10000000000000:ℚ),(458207062641/2000000000000:ℚ)⟩,⟨(79020452017/312500000000:ℚ),(531712104013/2000000000000:ℚ)⟩,⟨(3555876520487/10000000000000:ℚ),(3759647693463/10000000000000:ℚ)⟩,⟨(1973583972327/5000000000000:ℚ),(2074974064441/5000000000000:ℚ)⟩,⟨(85488898359/1000000000000:ℚ),(854888983591/10000000000000:ℚ)⟩,⟨(104294657327/2500000000000:ℚ),(417178629309/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(674128925561/2000000000000:ℚ),(3506887272481/10000000000000:ℚ)⟩,⟨(1551420112317/10000000000000:ℚ),(332083276229/2000000000000:ℚ)⟩,⟨(2396902846439/5000000000000:ℚ),(19950292039/40000000000:ℚ)⟩,⟨(1418441245547/5000000000000:ℚ),(3036189954093/10000000000000:ℚ)⟩,⟨(104294657327/2500000000000:ℚ),(417178629309/10000000000000:ℚ)⟩,⟨(3235202887/200000000000:ℚ),(161760144351/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(4960691836411/10000000000000:ℚ),(254451992287/500000000000:ℚ)⟩,⟨(678208423/7812500000:ℚ),(59310097571/625000000000:ℚ)⟩,⟨(6225181912359/10000000000000:ℚ),(199570190029/312500000000:ℚ)⟩,⟨(239477732811/1250000000000:ℚ),(209425999699/1000000000000:ℚ)⟩,⟨(3235202887/200000000000:ℚ),(161760144351/10000000000000:ℚ)⟩,⟨(39958996891/10000000000000:ℚ),(9989749223/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(6993312690863/10000000000000:ℚ),(442814965881/625000000000:ℚ)⟩,⟨(212189567877/5000000000000:ℚ),(238081085449/5000000000000:ℚ)⟩,⟨(7852140565179/10000000000000:ℚ),(3977566009317/5000000000000:ℚ)⟩,⟨(295220268351/2500000000000:ℚ),(8281081233/62500000000:ℚ)⟩,⟨(39958996891/10000000000000:ℚ),(9989749223/2500000000000:ℚ)⟩,⟨(261663443/1000000000000:ℚ),(2616634431/10000000000000:ℚ)⟩⟩)) (.cell (4096673194759/5000000000000:ℚ) (3256414357/2000000000000:ℚ) (10286728867/5000000000000:ℚ))) (.cell (1774552152057/1250000000000:ℚ) (0:ℚ) (1271849615129/10000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(119/40:ℝ),(247/80:ℝ),(13/100:ℝ),(47/100:ℝ),(1/4:ℝ),(1/2:ℝ),(1328159208269/1250000000000:ℝ),(187/500:ℝ),(234146460379/10000000000000:ℝ),(4364016222564038582326049/12500000000000000000000000:ℝ),(4543946449613/5000000000000:ℝ),(516257072327233191802705767/69722500000000000000000000000:ℝ),(20736925259369/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(10625273666151/10000000000000:ℚ),(1328159208269/1250000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=7) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(117073230189/5000000000000:ℚ),(234146460379/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=79) (d:=40) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(4494076872801/5000000000000:ℚ),(8988153745603/10000000000000:ℚ)⟩) (x:=(360429205143999875000000000/379669411363071356662366263:ℚ)) (n:=80) (d:=39) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(363515715969/400000000000:ℚ),(4543946449613/5000000000000:ℚ)⟩) (x:=(360429205143999875000000000/379669411363071356662366263:ℚ)) (n:=160) (d:=87) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20736925259369/10000000000000:ℚ),(2073692525937/1000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=79) (d:=119) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (188230445901/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(188230445901/400000000000:ℚ),(2352880573763/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=87) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P4R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P4R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨119,40,247,80,
  (1/2:ℚ),(23/50:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(56936586633/10000000000000:ℚ),(13747026823/2000000000000:ℚ)⟩,⟨(898266999253/400000000000:ℚ),(23154298405263/10000000000000:ℚ)⟩,⟨(303661795377/10000000000000:ℚ),(366587381943/10000000000000:ℚ)⟩,⟨(17109847604819/10000000000000:ℚ),(8820685106767/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(617565548231/2500000000000:ℚ),(98810487717/400000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.cell (19358938067/400000000000:ℚ) (4096673194759/5000000000000:ℚ) (98810487717/400000000000:ℚ)) (.tangent ⟨⟨(1361982472921/5000000000000:ℚ),(2856151343207/10000000000000:ℚ)⟩,⟨(369883604469/625000000000:ℚ),(6032342795163/10000000000000:ℚ)⟩,⟨(4150803726997/10000000000000:ℚ),(4352230618219/10000000000000:ℚ)⟩,⟨(7014089092153/10000000000000:ℚ),(3574721656393/5000000000000:ℚ)⟩,⟨(85488898359/1000000000000:ℚ),(854888983591/10000000000000:ℚ)⟩,⟨(3235202887/200000000000:ℚ),(161760144351/10000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.tangent ⟨⟨(4096673194759/5000000000000:ℚ),(103163141879/125000000000:ℚ)⟩,⟨(67696044391/400000000000:ℚ),(112848173581/625000000000:ℚ)⟩,⟨(8739569482153/10000000000000:ℚ),(4401627386837/5000000000000:ℚ)⟩,⟨(601742616809/2000000000000:ℚ),(3209903604081/10000000000000:ℚ)⟩,⟨(3235202887/200000000000:ℚ),(161760144351/10000000000000:ℚ)⟩,⟨(20573457733/10000000000000:ℚ),(10286728867/5000000000000:ℚ)⟩⟩) (.cell (1774552152057/1250000000000:ℚ) (0:ℚ) (1271849615129/10000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(119/40:ℝ),(247/80:ℝ),(13/100:ℝ),(47/100:ℝ),(1/2:ℝ),(1:ℝ),(1328159208269/1250000000000:ℝ),(23/50:ℝ),(234146460379/10000000000000:ℝ),(5439016222564038582326049/12500000000000000000000000:ℝ),(6061562445481/10000000000000:ℝ),(516257072327233191802705767/69722500000000000000000000000:ℝ),(20736925259369/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(10625273666151/10000000000000:ℚ),(1328159208269/1250000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=7) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(117073230189/5000000000000:ℚ),(234146460379/10000000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=79) (d:=40) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(5721345693401/10000000000000:ℚ),(2860672846701/5000000000000:ℚ)⟩) (x:=(360429205143999875000000000/473194411363071356662366263:ℚ)) (n:=80) (d:=39) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(151539061137/250000000000:ℚ),(6061562445481/10000000000000:ℚ)⟩) (x:=(360429205143999875000000000/473194411363071356662366263:ℚ)) (n:=160) (d:=87) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20736925259369/10000000000000:ℚ),(2073692525937/1000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=79) (d:=119) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (188230445901/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(188230445901/400000000000:ℚ),(2352880573763/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=87) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P4R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P5R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(247/80:ℝ),(16/5:ℝ),(13/100:ℝ),(47/100:ℝ),(0:ℝ),(1/8:ℝ),(11486983549971/10000000000000:ℝ),(27204705103/125000000000:ℝ),(23633079783/1250000000000:ℝ),(2448997711597526789663707/12500000000000000000000000:ℝ),(16713248843919/5000000000000:ℝ),(2064519584947605010329/189062500000000000000000:ℝ),(525445967573/250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(189064638263/10000000000000:ℚ),(23633079783/1250000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=167) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(33426497687837/10000000000000:ℚ),(16713248843919/5000000000000:ℚ)⟩) (x:=(136886553970487750000000000/71020933636328276900247503:ℚ)) (n:=160) (d:=87) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(597017898267/200000000000:ℚ),(29850894913351/10000000000000:ℚ)⟩) (x:=(136886553970487750000000000/71020933636328276900247503:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(525445967573/250000000000:ℚ),(21017838702921/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=167) (d:=247) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(27204705103/125000000000:ℚ),(2176376408241/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=11) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num; exact lb)


end HlawkaDualTwoLightRatio130P5R0

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P5R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨247,80,16,5,
  (1/8:ℚ),(73/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(5132253321/10000000000000:ℚ),(837281179/1250000000000:ℚ)⟩,⟨(5498335491733/5000000000000:ℚ),(11034805355561/10000000000000:ℚ)⟩,⟨(6843004429/1250000000000:ℚ),(35723996967/5000000000000:ℚ)⟩,⟨(5331719264711/5000000000000:ℚ),(2675104328621/2500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2633599057647/5000000000000:ℚ),(1053439623059/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(172621982327/10000000000000:ℚ),(199100884711/10000000000000:ℚ)⟩,⟨(2903047347289/5000000000000:ℚ),(1183627534301/2000000000000:ℚ)⟩,⟨(613767048277/10000000000000:ℚ),(176978564187/2500000000000:ℚ)⟩,⟨(6881297415797/10000000000000:ℚ),(3507044546077/5000000000000:ℚ)⟩,⟨(2633599057647/5000000000000:ℚ),(1053439623059/2000000000000:ℚ)⟩,⟨(468607838887/2000000000000:ℚ),(585759798609/2500000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(78976546983/1250000000000:ℚ),(696233558007/10000000000000:ℚ)⟩,⟨(647939002551/2000000000000:ℚ),(1685322313903/5000000000000:ℚ)⟩,⟨(748814667691/5000000000000:ℚ),(1650331396757/10000000000000:ℚ)⟩,⟨(1151891560091/2500000000000:ℚ),(4793805692879/10000000000000:ℚ)⟩,⟨(468607838887/2000000000000:ℚ),(585759798609/2500000000000:ℚ)⟩,⟨(1418601735073/10000000000000:ℚ),(709300867537/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(300198625567/2500000000000:ℚ),(1293692676653/10000000000000:ℚ)⟩,⟨(2049419318707/10000000000000:ℚ),(135428890917/625000000000:ℚ)⟩,⟨(582203395039/2500000000000:ℚ),(125448986827/500000000000:ℚ)⟩,⟨(840787412803/2500000000000:ℚ),(444484565061/1250000000000:ℚ)⟩,⟨(1418601735073/10000000000000:ℚ),(709300867537/5000000000000:ℚ)⟩,⟨(389484120953/5000000000000:ℚ),(778968241907/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(1807690767681/10000000000000:ℚ),(1919733172423/10000000000000:ℚ)⟩,⟨(138434771273/1000000000000:ℚ),(296801288513/2000000000000:ℚ)⟩,⟨(3085125576843/10000000000000:ℚ),(3276344614269/10000000000000:ℚ)⟩,⟨(1284032661083/5000000000000:ℚ),(344117435957/1250000000000:ℚ)⟩,⟨(389484120953/5000000000000:ℚ),(778968241907/10000000000000:ℚ)⟩,⟨(109796653333/2000000000000:ℚ),(274491633333/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(578122891581/2500000000000:ℚ),(2434650996153/10000000000000:ℚ)⟩,⟨(258677028867/2500000000000:ℚ),(1120606572033/10000000000000:ℚ)⟩,⟨(913576915091/2500000000000:ℚ),(961837430579/2500000000000:ℚ)⟩,⟨(2102264107619/10000000000000:ℚ),(569196988969/2500000000000:ℚ)⟩,⟨(109796653333/2000000000000:ℚ),(274491633333/5000000000000:ℚ)⟩,⟨(46244423567/1250000000000:ℚ),(369955388537/10000000000000:ℚ)⟩⟩)) (.split (-19/64:ℚ) (.tangent ⟨⟨(726657422721/2500000000000:ℚ),(3035672463493/10000000000000:ℚ)⟩,⟨(1877879167/25000000000:ℚ),(82272147883/1000000000000:ℚ)⟩,⟨(2138210347317/5000000000000:ℚ),(4466276727897/10000000000000:ℚ)⟩,⟨(843398362723/5000000000000:ℚ),(1847514899827/10000000000000:ℚ)⟩,⟨(46244423567/1250000000000:ℚ),(369955388537/10000000000000:ℚ)⟩,⟨(58818112263/2500000000000:ℚ),(235272449053/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1799051256063/5000000000000:ℚ),(745951030137/2000000000000:ℚ)⟩,⟨(263101100693/5000000000000:ℚ),(145898943179/2500000000000:ℚ)⟩,⟨(619028389183/1250000000000:ℚ),(5133426443953/10000000000000:ℚ)⟩,⟨(41270760893/312500000000:ℚ),(1464710958973/10000000000000:ℚ)⟩,⟨(58818112263/2500000000000:ℚ),(235272449053/10000000000000:ℚ)⟩,⟨(138401174859/10000000000000:ℚ),(6920058743/500000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(4835580825023/10000000000000:ℚ),(1240172959103/2500000000000:ℚ)⟩,⟨(141350005829/5000000000000:ℚ),(64091642047/2000000000000:ℚ)⟩,⟨(1517044964713/2500000000000:ℚ),(155629547809/250000000000:ℚ)⟩,⟨(861561940293/10000000000000:ℚ),(244158636369/2500000000000:ℚ)⟩,⟨(138401174859/10000000000000:ℚ),(6920058743/500000000000:ℚ)⟩,⟨(1297117509/400000000000:ℚ),(16213968863/5000000000000:ℚ)⟩⟩) (.cell (2903047347289/5000000000000:ℚ) (9432657517/2000000000000:ℚ) (16213968863/5000000000000:ℚ))) (.cell (325362934067/400000000000:ℚ) (0:ℚ) (8141035893/5000000000000:ℚ))) (.tangent ⟨⟨(11577149202631/5000000000000:ℚ),(4774718742519/2000000000000:ℚ)⟩,⟨(9432657517/2000000000000:ℚ),(28468293317/5000000000000:ℚ)⟩,⟨(17641370213533/10000000000000:ℚ),(9094702366703/5000000000000:ℚ)⟩,⟨(62884383447/2500000000000:ℚ),(151830897689/5000000000000:ℚ)⟩,⟨(3256414357/2000000000000:ℚ),(8141035893/5000000000000:ℚ)⟩,⟨(1176440286881/10000000000000:ℚ),(588220143441/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(247/80:ℝ),(16/5:ℝ),(13/100:ℝ),(47/100:ℝ),(1/8:ℝ),(1/4:ℝ),(11486983549971/10000000000000:ℝ),(73/250:ℝ),(23633079783/1250000000000:ℝ),(3378527201297526789663707/12500000000000000000000000:ℝ),(4624231255477/2500000000000:ℝ),(2064519584947605010329/189062500000000000000000:ℝ),(525445967573/250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(189064638263/10000000000000:ℚ),(23633079783/1250000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=167) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(18496925021907/10000000000000:ℚ),(4624231255477/2500000000000:ℚ)⟩) (x:=(136886553970487750000000000/97977288837628276900247503:ℚ)) (n:=160) (d:=87) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(3492118321843/2000000000000:ℚ),(136410871947/78125000000:ℚ)⟩) (x:=(136886553970487750000000000/97977288837628276900247503:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(525445967573/250000000000:ℚ),(21017838702921/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=167) (d:=247) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (27204705103/62500000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(27204705103/62500000000:ℚ),(4352752816481/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=6) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P5R1

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P5R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨247,80,16,5,
  (1/4:ℚ),(189/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(9432657517/2000000000000:ℚ),(28468293317/5000000000000:ℚ)⟩,⟨(12058425326743/10000000000000:ℚ),(12140948136731/10000000000000:ℚ)⟩,⟨(62884383447/2500000000000:ℚ),(151830897689/5000000000000:ℚ)⟩,⟨(2837276547469/2500000000000:ℚ),(2856693679231/2500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(468607838887/2000000000000:ℚ),(585759798609/2500000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(442570133637/5000000000000:ℚ),(963898277701/10000000000000:ℚ)⟩,⟨(4538664671697/10000000000000:ℚ),(1166619489293/2500000000000:ℚ)⟩,⟨(1888299236851/10000000000000:ℚ),(2056316325761/10000000000000:ℚ)⟩,⟨(1452372694943/2500000000000:ℚ),(5973091785179/10000000000000:ℚ)⟩,⟨(468607838887/2000000000000:ℚ),(585759798609/2500000000000:ℚ)⟩,⟨(389484120953/5000000000000:ℚ),(778968241907/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2049419318707/10000000000000:ℚ),(135428890917/625000000000:ℚ)⟩,⟨(601274012083/2500000000000:ℚ),(505730892909/2000000000000:ℚ)⟩,⟨(840787412803/2500000000000:ℚ),(444484565061/1250000000000:ℚ)⟩,⟨(3754296270567/10000000000000:ℚ),(789433588931/2000000000000:ℚ)⟩,⟨(389484120953/5000000000000:ℚ),(778968241907/10000000000000:ℚ)⟩,⟨(46244423567/1250000000000:ℚ),(369955388537/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(726657422721/2500000000000:ℚ),(3035672463493/10000000000000:ℚ)⟩,⟨(41447778481/250000000000:ℚ),(1766031921633/10000000000000:ℚ)⟩,⟨(2138210347317/5000000000000:ℚ),(4466276727897/10000000000000:ℚ)⟩,⟨(363377783943/1250000000000:ℚ),(3096603917383/10000000000000:ℚ)⟩,⟨(46244423567/1250000000000:ℚ),(369955388537/10000000000000:ℚ)⟩,⟨(58818112263/2500000000000:ℚ),(235272449053/10000000000000:ℚ)⟩⟩) (.split (-35/128:ℚ) (.tangent ⟨⟨(3415667584123/10000000000000:ℚ),(3547127886801/10000000000000:ℚ)⟩,⟨(338125507719/2500000000000:ℚ),(725527473577/5000000000000:ℚ)⟩,⟨(955640329547/2000000000000:ℚ),(2481051199511/5000000000000:ℚ)⟩,⟨(1263651532497/5000000000000:ℚ),(338932542401/1250000000000:ℚ)⟩,⟨(58818112263/2500000000000:ℚ),(235272449053/10000000000000:ℚ)⟩,⟨(912576561/50000000000:ℚ),(182515312201/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3787127131461/10000000000000:ℚ),(783727206343/2000000000000:ℚ)⟩,⟨(1171926182437/10000000000000:ℚ),(1263671621111/10000000000000:ℚ)⟩,⟨(5129653680709/10000000000000:ℚ),(1061556427639/2000000000000:ℚ)⟩,⟨(2290176356519/10000000000000:ℚ),(38585393011/156250000000:ℚ)⟩,⟨(912576561/50000000000:ℚ),(182515312201/10000000000000:ℚ)⟩,⟨(138401174859/10000000000000:ℚ),(6920058743/500000000000:ℚ)⟩⟩)))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.split (-29/128:ℚ) (.tangent ⟨⟨(1046364208733/2500000000000:ℚ),(4315597866083/10000000000000:ℚ)⟩,⟨(1008658499857/10000000000000:ℚ),(546687037681/5000000000000:ℚ)⟩,⟨(686844198553/1250000000000:ℚ),(2832802701839/5000000000000:ℚ)⟩,⟨(2065732607707/10000000000000:ℚ),(1119615053171/5000000000000:ℚ)⟩,⟨(138401174859/10000000000000:ℚ),(6920058743/500000000000:ℚ)⟩,⟨(1021275791/100000000000:ℚ),(102127579101/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(230584175397/500000000000:ℚ),(296180834023/625000000000:ℚ)⟩,⟨(861752173509/10000000000000:ℚ),(469656518847/5000000000000:ℚ)⟩,⟨(2936793477693/5000000000000:ℚ),(6035605453523/10000000000000:ℚ)⟩,⟨(1853853415281/10000000000000:ℚ),(2020707039073/10000000000000:ℚ)⟩,⟨(1021275791/100000000000:ℚ),(102127579101/10000000000000:ℚ)⟩,⟨(72898640737/10000000000000:ℚ),(36449320369/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5305592054533/10000000000000:ℚ),(2712571434159/5000000000000:ℚ)⟩,⟨(167505361391/2500000000000:ℚ),(184203989187/2500000000000:ℚ)⟩,⟨(1616942340429/2500000000000:ℚ),(6613507496617/10000000000000:ℚ)⟩,⟨(1559322636949/10000000000000:ℚ),(857385840579/5000000000000:ℚ)⟩,⟨(72898640737/10000000000000:ℚ),(36449320369/5000000000000:ℚ)⟩,⟨(1297117509/400000000000:ℚ),(16213968863/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(3451386736027/5000000000000:ℚ),(437082043179/625000000000:ℚ)⟩,⟨(378227549081/10000000000000:ℚ),(84875827151/2000000000000:ℚ)⟩,⟨(3875241247469/5000000000000:ℚ),(392607028259/500000000000:ℚ)⟩,⟨(1052459267009/10000000000000:ℚ),(236176214681/2000000000000:ℚ)⟩,⟨(1297117509/400000000000:ℚ),(16213968863/5000000000000:ℚ)⟩,⟨(47887213/250000000000:ℚ),(1915488521/10000000000000:ℚ)⟩⟩)) (.cell (325362934067/400000000000:ℚ) (12885819441/10000000000000:ℚ) (8141035893/5000000000000:ℚ))) (.cell (14385779955411/10000000000000:ℚ) (0:ℚ) (588220143441/5000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(247/80:ℝ),(16/5:ℝ),(13/100:ℝ),(47/100:ℝ),(1/4:ℝ),(1/2:ℝ),(11486983549971/10000000000000:ℝ),(189/500:ℝ),(23633079783/1250000000000:ℝ),(4453527201297526789663707/12500000000000000000000000:ℝ),(11128913096019/10000000000000:ℝ),(2064519584947605010329/189062500000000000000000:ℝ),(525445967573/250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(189064638263/10000000000000:ℚ),(23633079783/1250000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=167) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(5564456548009/5000000000000:ℚ),(11128913096019/10000000000000:ℚ)⟩) (x:=(10529734920806750000000000/9934791449048328992326731:ℚ)) (n:=160) (d:=87) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(110178741061/100000000000:ℚ),(11017874106101/10000000000000:ℚ)⟩) (x:=(10529734920806750000000000/9934791449048328992326731:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(525445967573/250000000000:ℚ),(21017838702921/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=167) (d:=247) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (27204705103/62500000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(27204705103/62500000000:ℚ),(4352752816481/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=6) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P5R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio130P5R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨247,80,16,5,
  (1/2:ℚ),(237/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(9432657517/2000000000000:ℚ),(28468293317/5000000000000:ℚ)⟩,⟨(11577149202631/5000000000000:ℚ),(4774718742519/2000000000000:ℚ)⟩,⟨(62884383447/2500000000000:ℚ),(151830897689/5000000000000:ℚ)⟩,⟨(17641370213533/10000000000000:ℚ),(9094702366703/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(468607838887/2000000000000:ℚ),(585759798609/2500000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.cell (433411126923/10000000000000:ℚ) (325362934067/400000000000:ℚ) (585759798609/2500000000000:ℚ)) (.tangent ⟨⟨(6494740767/25000000000:ℚ),(2723964945843/10000000000000:ℚ)⟩,⟨(2903047347289/5000000000000:ℚ),(1183627534301/2000000000000:ℚ)⟩,⟨(3958699134171/10000000000000:ℚ),(2075401863499/5000000000000:ℚ)⟩,⟨(6881297415797/10000000000000:ℚ),(3507044546077/5000000000000:ℚ)⟩,⟨(389484120953/5000000000000:ℚ),(778968241907/10000000000000:ℚ)⟩,⟨(138401174859/10000000000000:ℚ),(6920058743/500000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(2903047347289/5000000000000:ℚ),(1183627534301/2000000000000:ℚ)⟩,⟨(6494740767/25000000000:ℚ),(2723964945843/10000000000000:ℚ)⟩,⟨(6881297415797/10000000000000:ℚ),(3507044546077/5000000000000:ℚ)⟩,⟨(3958699134171/10000000000000:ℚ),(2075401863499/5000000000000:ℚ)⟩,⟨(138401174859/10000000000000:ℚ),(6920058743/500000000000:ℚ)⟩,⟨(47887213/250000000000:ℚ),(1915488521/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5498335491733/5000000000000:ℚ),(11034805355561/10000000000000:ℚ)⟩,⟨(442570133637/5000000000000:ℚ),(963898277701/10000000000000:ℚ)⟩,⟨(5331719264711/5000000000000:ℚ),(2675104328621/2500000000000:ℚ)⟩,⟨(1888299236851/10000000000000:ℚ),(2056316325761/10000000000000:ℚ)⟩,⟨(47887213/250000000000:ℚ),(1915488521/10000000000000:ℚ)⟩,⟨(3256414357/2000000000000:ℚ),(8141035893/5000000000000:ℚ)⟩⟩)) (.cell (14385779955411/10000000000000:ℚ) (0:ℚ) (588220143441/5000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(247/80:ℝ),(16/5:ℝ),(13/100:ℝ),(47/100:ℝ),(1/2:ℝ),(1:ℝ),(11486983549971/10000000000000:ℝ),(237/500:ℝ),(23633079783/1250000000000:ℝ),(5653527201297526789663707/12500000000000000000000000:ℝ),(7402961844067/10000000000000:ℝ),(2064519584947605010329/189062500000000000000000:ℝ),(525445967573/250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(189064638263/10000000000000:ℚ),(23633079783/1250000000000:ℚ)⟩) (x:=(13/87:ℚ)) (n:=167) (d:=80) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1435243973303/2000000000000:ℚ),(1794054966629/2500000000000:ℚ)⟩) (x:=(136886553970487750000000000/163952288837628276900247503:ℚ)) (n:=160) (d:=87) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(3701480922033/5000000000000:ℚ),(7402961844067/10000000000000:ℚ)⟩) (x:=(136886553970487750000000000/163952288837628276900247503:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(525445967573/250000000000:ℚ),(21017838702921/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=167) (d:=247) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (27204705103/62500000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(27204705103/62500000000:ℚ),(4352752816481/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=6) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio130P5R3

end

section

open Set HlawkaDualTwoLightJointPositiveRatio
open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaDualTwoLightRatio130GroupedVerified

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

private theorem select {p w u v : ℝ} (hP : p∈Icc (11/4:ℝ) (16/5:ℝ))
    (hHead : w≤(47/100:ℝ)) (hu : 0<u) (hv : 0<v) (hsum : u+v≤(13/100:ℝ)) :
    ∃ D : Window, D.Valid ∧ p∈Icc D.lo D.hi ∧ w≤D.head ∧ D.pair u v := by
  let r := lightRatio u v
  have rRange : r∈Ioc (0:ℝ) 1 := lightRatio_mem hu hv
  by_cases pUp0 : p≤(889/320:ℝ)
  · by_cases rUp0 : r≤(1/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R0.profile,HlawkaDualTwoLightRatio130P0R0.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R0.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R0.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R0.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R0.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio130P0R0.profile] using rUp0⟩⟩⟩
    by_cases rUp1 : r≤(1/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R1.profile,HlawkaDualTwoLightRatio130P0R1.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R1.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R1.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R1.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R1.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio130P0R1.profile] using rUp1⟩⟩⟩
    by_cases rUp2 : r≤(5/32:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R2.profile,HlawkaDualTwoLightRatio130P0R2.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R2.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R2.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R2.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R2.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio130P0R2.profile] using rUp2⟩⟩⟩
    by_cases rUp3 : r≤(3/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R3.profile,HlawkaDualTwoLightRatio130P0R3.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R3.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R3.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R3.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R3.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio130P0R3.profile] using rUp3⟩⟩⟩
    by_cases rUp4 : r≤(7/32:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R4.profile,HlawkaDualTwoLightRatio130P0R4.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R4.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R4.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R4.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R4.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio130P0R4.profile] using rUp4⟩⟩⟩
    by_cases rUp5 : r≤(1/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R5.profile,HlawkaDualTwoLightRatio130P0R5.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R5.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R5.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R5.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R5.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R5.profile] using (le_of_not_ge rUp4),by simpa [HlawkaDualTwoLightRatio130P0R5.profile] using rUp5⟩⟩⟩
    by_cases rUp6 : r≤(9/32:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R6.profile,HlawkaDualTwoLightRatio130P0R6.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R6.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R6.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R6.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R6.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R6.profile] using (le_of_not_ge rUp5),by simpa [HlawkaDualTwoLightRatio130P0R6.profile] using rUp6⟩⟩⟩
    by_cases rUp7 : r≤(5/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R7.profile,HlawkaDualTwoLightRatio130P0R7.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R7.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R7.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R7.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R7.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R7.profile] using (le_of_not_ge rUp6),by simpa [HlawkaDualTwoLightRatio130P0R7.profile] using rUp7⟩⟩⟩
    by_cases rUp8 : r≤(3/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R8.profile,HlawkaDualTwoLightRatio130P0R8.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R8.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R8.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R8.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R8.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R8.profile] using (le_of_not_ge rUp7),by simpa [HlawkaDualTwoLightRatio130P0R8.profile] using rUp8⟩⟩⟩
    by_cases rUp9 : r≤(1/2:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P0R9.profile,HlawkaDualTwoLightRatio130P0R9.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R9.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R9.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R9.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R9.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R9.profile] using (le_of_not_ge rUp8),by simpa [HlawkaDualTwoLightRatio130P0R9.profile] using rUp9⟩⟩⟩
    exact ⟨HlawkaDualTwoLightRatio130P0R10.profile,HlawkaDualTwoLightRatio130P0R10.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R10.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio130P0R10.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio130P0R10.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P0R10.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P0R10.profile] using (le_of_not_ge rUp9),by simpa [HlawkaDualTwoLightRatio130P0R10.profile] using rRange.2⟩⟩⟩
  by_cases pUp1 : p≤(449/160:ℝ)
  · by_cases rUp0 : r≤(1/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P1R0.profile,HlawkaDualTwoLightRatio130P1R0.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R0.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio130P1R0.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio130P1R0.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R0.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P1R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio130P1R0.profile] using rUp0⟩⟩⟩
    by_cases rUp1 : r≤(1/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P1R1.profile,HlawkaDualTwoLightRatio130P1R1.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R1.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio130P1R1.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio130P1R1.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R1.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P1R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio130P1R1.profile] using rUp1⟩⟩⟩
    by_cases rUp2 : r≤(1/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P1R2.profile,HlawkaDualTwoLightRatio130P1R2.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R2.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio130P1R2.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio130P1R2.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R2.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P1R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio130P1R2.profile] using rUp2⟩⟩⟩
    by_cases rUp3 : r≤(1/2:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P1R3.profile,HlawkaDualTwoLightRatio130P1R3.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R3.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio130P1R3.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio130P1R3.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R3.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P1R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio130P1R3.profile] using rUp3⟩⟩⟩
    exact ⟨HlawkaDualTwoLightRatio130P1R4.profile,HlawkaDualTwoLightRatio130P1R4.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R4.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio130P1R4.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio130P1R4.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P1R4.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P1R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio130P1R4.profile] using rRange.2⟩⟩⟩
  by_cases pUp2 : p≤(229/80:ℝ)
  · by_cases rUp0 : r≤(1/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P2R0.profile,HlawkaDualTwoLightRatio130P2R0.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R0.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio130P2R0.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio130P2R0.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R0.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P2R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio130P2R0.profile] using rUp0⟩⟩⟩
    by_cases rUp1 : r≤(1/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P2R1.profile,HlawkaDualTwoLightRatio130P2R1.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R1.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio130P2R1.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio130P2R1.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R1.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P2R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio130P2R1.profile] using rUp1⟩⟩⟩
    by_cases rUp2 : r≤(1/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P2R2.profile,HlawkaDualTwoLightRatio130P2R2.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R2.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio130P2R2.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio130P2R2.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R2.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P2R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio130P2R2.profile] using rUp2⟩⟩⟩
    by_cases rUp3 : r≤(1/2:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P2R3.profile,HlawkaDualTwoLightRatio130P2R3.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R3.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio130P2R3.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio130P2R3.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R3.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P2R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio130P2R3.profile] using rUp3⟩⟩⟩
    exact ⟨HlawkaDualTwoLightRatio130P2R4.profile,HlawkaDualTwoLightRatio130P2R4.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R4.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio130P2R4.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio130P2R4.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P2R4.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P2R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio130P2R4.profile] using rRange.2⟩⟩⟩
  by_cases pUp3 : p≤(119/40:ℝ)
  · by_cases rUp0 : r≤(1/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P3R0.profile,HlawkaDualTwoLightRatio130P3R0.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R0.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio130P3R0.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio130P3R0.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R0.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P3R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio130P3R0.profile] using rUp0⟩⟩⟩
    by_cases rUp1 : r≤(1/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P3R1.profile,HlawkaDualTwoLightRatio130P3R1.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R1.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio130P3R1.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio130P3R1.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R1.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P3R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio130P3R1.profile] using rUp1⟩⟩⟩
    by_cases rUp2 : r≤(1/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P3R2.profile,HlawkaDualTwoLightRatio130P3R2.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R2.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio130P3R2.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio130P3R2.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R2.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P3R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio130P3R2.profile] using rUp2⟩⟩⟩
    by_cases rUp3 : r≤(1/2:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P3R3.profile,HlawkaDualTwoLightRatio130P3R3.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R3.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio130P3R3.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio130P3R3.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R3.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P3R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio130P3R3.profile] using rUp3⟩⟩⟩
    exact ⟨HlawkaDualTwoLightRatio130P3R4.profile,HlawkaDualTwoLightRatio130P3R4.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R4.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio130P3R4.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio130P3R4.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P3R4.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P3R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio130P3R4.profile] using rRange.2⟩⟩⟩
  by_cases pUp4 : p≤(247/80:ℝ)
  · by_cases rUp0 : r≤(1/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P4R0.profile,HlawkaDualTwoLightRatio130P4R0.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P4R0.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio130P4R0.profile] using pUp4⟩,
        by simpa [HlawkaDualTwoLightRatio130P4R0.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P4R0.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P4R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio130P4R0.profile] using rUp0⟩⟩⟩
    by_cases rUp1 : r≤(1/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P4R1.profile,HlawkaDualTwoLightRatio130P4R1.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P4R1.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio130P4R1.profile] using pUp4⟩,
        by simpa [HlawkaDualTwoLightRatio130P4R1.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P4R1.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P4R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio130P4R1.profile] using rUp1⟩⟩⟩
    by_cases rUp2 : r≤(1/2:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio130P4R2.profile,HlawkaDualTwoLightRatio130P4R2.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P4R2.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio130P4R2.profile] using pUp4⟩,
        by simpa [HlawkaDualTwoLightRatio130P4R2.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P4R2.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P4R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio130P4R2.profile] using rUp2⟩⟩⟩
    exact ⟨HlawkaDualTwoLightRatio130P4R3.profile,HlawkaDualTwoLightRatio130P4R3.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio130P4R3.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio130P4R3.profile] using pUp4⟩,
        by simpa [HlawkaDualTwoLightRatio130P4R3.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio130P4R3.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio130P4R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio130P4R3.profile] using rRange.2⟩⟩⟩
  by_cases rUp0 : r≤(1/8:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio130P5R0.profile,HlawkaDualTwoLightRatio130P5R0.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio130P5R0.profile] using (le_of_not_ge pUp4),by simpa [HlawkaDualTwoLightRatio130P5R0.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio130P5R0.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio130P5R0.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio130P5R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio130P5R0.profile] using rUp0⟩⟩⟩
  by_cases rUp1 : r≤(1/4:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio130P5R1.profile,HlawkaDualTwoLightRatio130P5R1.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio130P5R1.profile] using (le_of_not_ge pUp4),by simpa [HlawkaDualTwoLightRatio130P5R1.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio130P5R1.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio130P5R1.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio130P5R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio130P5R1.profile] using rUp1⟩⟩⟩
  by_cases rUp2 : r≤(1/2:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio130P5R2.profile,HlawkaDualTwoLightRatio130P5R2.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio130P5R2.profile] using (le_of_not_ge pUp4),by simpa [HlawkaDualTwoLightRatio130P5R2.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio130P5R2.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio130P5R2.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio130P5R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio130P5R2.profile] using rUp2⟩⟩⟩
  exact ⟨HlawkaDualTwoLightRatio130P5R3.profile,HlawkaDualTwoLightRatio130P5R3.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio130P5R3.profile] using (le_of_not_ge pUp4),by simpa [HlawkaDualTwoLightRatio130P5R3.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio130P5R3.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio130P5R3.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio130P5R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio130P5R3.profile] using rRange.2⟩⟩⟩

theorem scalar {p : ℝ} (hP : p∈Icc (11/4:ℝ) (16/5:ℝ))
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hW : ∑ i,w i=1) (hHead : w 0≤(47/100:ℝ))
    (hPair : w 2+w 3≤(13/100:ℝ) ∨ w 1+w 3≤(13/100:ℝ) ∨ w 2+w 1≤(13/100:ℝ)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  rcases hPair with lower|lower|lower
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 2) (hw 3) lower
    exact scalar_of_window sound span w hw hW head (.inl pair)
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 1) (hw 3) lower
    exact scalar_of_window sound span w hw hW head (.inr (.inl pair))
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 2) (hw 1) lower
    exact scalar_of_window sound span w hw hW head (.inr (.inr pair))


end HlawkaDualTwoLightRatio130GroupedVerified

end

section
namespace HlawkaDualTwoLightActivationScalar
theorem activation_lower : (27/10:ℝ)≤Real.log 3/Real.log (3/2) := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3/2))).2
  have h := Real.log_lt_log (show 0<(3/2:ℝ)^27 by positivity)
    (show (3/2:ℝ)^27<(3:ℝ)^10 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  linarith only [h]

end HlawkaDualTwoLightActivationScalar

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(0:ℝ),(1/16:ℝ),(1:ℝ),(1486508893753/5000000000000:ℝ),(2006318883/80000000000:ℝ),(2722227927131/10000000000000:ℝ),(942561150131/2000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(570921239709/1250000000000:ℚ),(4567369917673/10000000000000:ℚ)⟩) (x:=(367500000000000/487278798956449:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2356402875327/5000000000000:ℚ),(942561150131/2000000000000:ℚ)⟩) (x:=(367500000000000/487278798956449:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(1486508893753/5000000000000:ℚ),(2973017787507/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=7) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num; exact lb)


end HlawkaDualTwoLightRatio105LowP0R0

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (1/16:ℚ),(89/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(14890902159/10000000000000:ℚ),(15986812147/10000000000000:ℚ)⟩,⟨(286373112233/312500000000:ℚ),(9172672044061/10000000000000:ℚ)⟩,⟨(158836289697/10000000000000:ℚ),(21315749529/1250000000000:ℚ)⟩,⟨(9459550546019/10000000000000:ℚ),(9468564690643/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5684857271877/10000000000000:ℚ),(2842428635939/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(76373812251/2500000000000:ℚ),(6346900359/200000000000:ℚ)⟩,⟨(1014384440793/2000000000000:ℚ),(5109623288359/10000000000000:ℚ)⟩,⟨(543102664897/5000000000000:ℚ),(1128337841599/10000000000000:ℚ)⟩,⟨(259682416843/400000000000:ℚ),(6540317809099/10000000000000:ℚ)⟩,⟨(5684857271877/10000000000000:ℚ),(2842428635939/5000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(465827825971/5000000000000:ℚ),(956092495293/10000000000000:ℚ)⟩,⟨(183671044129/625000000000:ℚ),(595651934671/2000000000000:ℚ)⟩,⟨(138023059547/625000000000:ℚ),(35410833159/156250000000:ℚ)⟩,⟨(4587296321661/10000000000000:ℚ),(4648990709627/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(1789835530469/10000000000000:ℚ),(178983553047/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(202222008343/1250000000000:ℚ),(825122427147/5000000000000:ℚ)⟩,⟨(118869985807/625000000000:ℚ),(968334835521/5000000000000:ℚ)⟩,⟨(3137505099141/10000000000000:ℚ),(1600237434467/5000000000000:ℚ)⟩,⟨(3477796156181/10000000000000:ℚ),(442667353381/1250000000000:ℚ)⟩,⟨(1789835530469/10000000000000:ℚ),(178983553047/1000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(143704734001/625000000000:ℚ),(1168222383823/5000000000000:ℚ)⟩,⟨(162831957101/1250000000000:ℚ),(1331944208439/10000000000000:ℚ)⟩,⟨(3924097269789/10000000000000:ℚ),(79750648069/200000000000:ℚ)⟩,⟨(136672068911/500000000000:ℚ),(22359194581/80000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(387754903619/5000000000000:ℚ),(775509807239/10000000000000:ℚ)⟩⟩) (.split (-47/128:ℚ) (.tangent ⟨⟨(2698871376133/10000000000000:ℚ),(109508407613/400000000000:ℚ)⟩,⟨(263782405051/2500000000000:ℚ),(1081335997009/10000000000000:ℚ)⟩,⟨(4345352655913/10000000000000:ℚ),(4407885589453/10000000000000:ℚ)⟩,⟨(597595537107/2500000000000:ℚ),(2449752347207/10000000000000:ℚ)⟩,⟨(387754903619/5000000000000:ℚ),(775509807239/10000000000000:ℚ)⟩,⟨(655382825141/10000000000000:ℚ),(327691412571/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(298827761791/1000000000000:ℚ),(605582920773/2000000000000:ℚ)⟩,⟨(908124691331/10000000000000:ℚ),(932204445477/10000000000000:ℚ)⟩,⟨(4636358001121/10000000000000:ℚ),(4697855385391/10000000000000:ℚ)⟩,⟨(543177385469/2500000000000:ℚ),(55758022907/250000000000:ℚ)⟩,⟨(655382825141/10000000000000:ℚ),(327691412571/5000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩⟩))) (.split (-19/64:ℚ) (.split (-41/128:ℚ) (.tangent ⟨⟨(3296699778853/10000000000000:ℚ),(1668425115943/5000000000000:ℚ)⟩,⟨(774861125947/10000000000000:ℚ),(199196379081/2500000000000:ℚ)⟩,⟨(2467705097621/5000000000000:ℚ),(2497759237903/5000000000000:ℚ)⟩,⟨(392800887609/2000000000000:ℚ),(2019575170087/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(452023457473/10000000000000:ℚ),(226011728737/5000000000000:ℚ)⟩⟩) (.split (-79/256:ℚ) (.tangent ⟨⟨(354080636761/1000000000000:ℚ),(447642256141/1250000000000:ℚ)⟩,⟨(683581352579/10000000000000:ℚ),(351942399749/5000000000000:ℚ)⟩,⟨(5164936923693/10000000000000:ℚ),(2611884161187/5000000000000:ℚ)⟩,⟨(362687722819/2000000000000:ℚ),(1867300607993/10000000000000:ℚ)⟩,⟨(452023457473/10000000000000:ℚ),(226011728737/5000000000000:ℚ)⟩,⟨(408444434463/10000000000000:ℚ),(12763888577/312500000000:ℚ)⟩⟩) (.split (-155/512:ℚ) (.tangent ⟨⟨(916761844913/2500000000000:ℚ),(148295995331/400000000000:ℚ)⟩,⟨(128127935343/2000000000000:ℚ),(330067371619/5000000000000:ℚ)⟩,⟨(5281373441299/10000000000000:ℚ),(333718132953/625000000000:ℚ)⟩,⟨(348018583001/2000000000000:ℚ),(1793045032031/10000000000000:ℚ)⟩,⟨(408444434463/10000000000000:ℚ),(12763888577/312500000000:ℚ)⟩,⟨(193846484603/5000000000000:ℚ),(387692969207/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1876388668853/5000000000000:ℚ),(758623369403/2000000000000:ℚ)⟩,⟨(980783957/16000000000:ℚ),(315973860579/5000000000000:ℚ)⟩,⟨(535961505413/1000000000000:ℚ),(5417226849851/10000000000000:ℚ)⟩,⟨(169191841639/1000000000000:ℚ),(43606096123/250000000000:ℚ)⟩,⟨(193846484603/5000000000000:ℚ),(387692969207/10000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩⟩)))) (.split (-35/128:ℚ) (.split (-73/256:ℚ) (.split (-149/512:ℚ) (.tangent ⟨⟨(383977199499/1000000000000:ℚ),(3880076484867/10000000000000:ℚ)⟩,⟨(146527960633/2500000000000:ℚ),(302266984641/5000000000000:ℚ)⟩,⟨(42487103679/78125000000:ℚ),(5495433361693/10000000000000:ℚ)⟩,⟨(164432473083/1000000000000:ℚ),(1696007628889/10000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩,⟨(34821891359/1000000000000:ℚ),(348218913591/10000000000000:ℚ)⟩⟩) (.split (-295/1024:ℚ) (.tangent ⟨⟨(1952926358673/5000000000000:ℚ),(986529054399/2500000000000:ℚ)⟩,⟨(113290789889/2000000000000:ℚ),(584475686549/10000000000000:ℚ)⟩,⟨(1099544517543/2000000000000:ℚ),(5554395885661/10000000000000:ℚ)⟩,⟨(64360482023/400000000000:ℚ),(1660202782317/10000000000000:ℚ)⟩,⟨(34821891359/1000000000000:ℚ),(348218913591/10000000000000:ℚ)⟩,⟨(338766144463/10000000000000:ℚ),(21172884029/625000000000:ℚ)⟩⟩) (.tangent ⟨⟨(987576469487/2500000000000:ℚ),(1995267467031/5000000000000:ℚ)⟩,⟨(553584913577/10000000000000:ℚ),(571340438057/10000000000000:ℚ)⟩,⟨(1384364551341/2500000000000:ℚ),(5593850475673/10000000000000:ℚ)⟩,⟨(792826505599/5000000000000:ℚ),(1636510793203/10000000000000:ℚ)⟩,⟨(338766144463/10000000000000:ℚ),(21172884029/625000000000:ℚ)⟩,⟨(329477281419/10000000000000:ℚ),(16473864071/500000000000:ℚ)⟩⟩))) (.split (-143/512:ℚ) (.split (-289/1024:ℚ) (.tangent ⟨⟨(499384958501/1250000000000:ℚ),(504408564987/1250000000000:ℚ)⟩,⟨(540903482933/10000000000000:ℚ),(279196708347/5000000000000:ℚ)⟩,⟨(5577316400873/10000000000000:ℚ),(2816710950493/5000000000000:ℚ)⟩,⟨(1562440526159/10000000000000:ℚ),(161296151959/1000000000000:ℚ)⟩,⟨(329477281419/10000000000000:ℚ),(16473864071/500000000000:ℚ)⟩,⟨(80087780653/2500000000000:ℚ),(320351122613/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4040175074587/10000000000000:ℚ),(1020079476399/2500000000000:ℚ)⟩,⟨(264204237767/5000000000000:ℚ),(109126696771/2000000000000:ℚ)⟩,⟨(5617297048713/10000000000000:ℚ),(1418277506901/2500000000000:ℚ)⟩,⟨(307874980909/2000000000000:ℚ),(1589555298627/10000000000000:ℚ)⟩,⟨(80087780653/2500000000000:ℚ),(320351122613/10000000000000:ℚ)⟩,⟨(77846615683/2500000000000:ℚ),(311386462733/10000000000000:ℚ)⟩⟩)) (.split (-283/1024:ℚ) (.tangent ⟨⟨(817118616747/2000000000000:ℚ),(825136804119/2000000000000:ℚ)⟩,⟨(516098706899/10000000000000:ℚ),(266529749117/5000000000000:ℚ)⟩,⟨(1131480004799/2000000000000:ℚ),(571291472223/1000000000000:ℚ)⟩,⟨(379114114681/2500000000000:ℚ),(48946639723/312500000000:ℚ)⟩,⟨(77846615683/2500000000000:ℚ),(311386462733/10000000000000:ℚ)⟩,⟨(151291046479/5000000000000:ℚ),(302582092959/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4131334680499/10000000000000:ℚ),(4171367793263/10000000000000:ℚ)⟩,⟨(7874577969/156250000000:ℚ),(520670315793/10000000000000:ℚ)⟩,⟨(5697625202467/10000000000000:ℚ),(2876417926129/5000000000000:ℚ)⟩,⟨(74684275221/500000000000:ℚ),(1543173381683/10000000000000:ℚ)⟩,⟨(151291046479/5000000000000:ℚ),(302582092959/10000000000000:ℚ)⟩,⟨(293936800917/10000000000000:ℚ),(146968400459/5000000000000:ℚ)⟩⟩)))) (.split (-67/256:ℚ) (.split (-137/512:ℚ) (.split (-277/1024:ℚ) (.tangent ⟨⟨(4177400848929/10000000000000:ℚ),(4217370150921/10000000000000:ℚ)⟩,⟨(123007533829/2500000000000:ℚ),(254232394867/5000000000000:ℚ)⟩,⟨(5737972460501/10000000000000:ℚ),(1448218321443/2500000000000:ℚ)⟩,⟨(1471062360769/10000000000000:ℚ),(1520198378649/10000000000000:ℚ)⟩,⟨(293936800917/10000000000000:ℚ),(146968400459/5000000000000:ℚ)⟩,⟨(28544937063/1000000000000:ℚ),(285449370631/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(52797407151/125000000000:ℚ),(2131846009919/5000000000000:ℚ)⟩,⟨(240134475321/5000000000000:ℚ),(124110442617/2500000000000:ℚ)⟩,⟨(5778441675097/10000000000000:ℚ),(1166605378307/2000000000000:ℚ)⟩,⟨(181073418799/1250000000000:ℚ),(187170976789/1250000000000:ℚ)⟩,⟨(28544937063/1000000000000:ℚ),(285449370631/10000000000000:ℚ)⟩,⟨(4329977851/156250000000:ℚ),(55423716493/2000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(4293992719909/10000000000000:ℚ),(2166887965237/5000000000000:ℚ)⟩,⟨(231482595329/5000000000000:ℚ),(478746920123/10000000000000:ℚ)⟩,⟨(5839373897991/10000000000000:ℚ),(2946737418861/5000000000000:ℚ)⟩,⟨(707576649603/5000000000000:ℚ),(1463393570763/10000000000000:ℚ)⟩,⟨(4329977851/156250000000:ℚ),(55423716493/2000000000000:ℚ)⟩,⟨(130461017697/5000000000000:ℚ),(52184407079/2000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(2218305187287/5000000000000:ℚ),(4476119165157/10000000000000:ℚ)⟩,⟨(429559689147/10000000000000:ℚ),(444565738903/10000000000000:ℚ)⟩,⟨(2981029543021/5000000000000:ℚ),(3007576131969/5000000000000:ℚ)⟩,⟨(269858356863/2000000000000:ℚ),(698213675823/5000000000000:ℚ)⟩,⟨(130461017697/5000000000000:ℚ),(52184407079/2000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩))))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.split (-29/128:ℚ) (.split (-61/256:ℚ) (.tangent ⟨⟨(4631405010091/10000000000000:ℚ),(2335229322847/5000000000000:ℚ)⟩,⟨(387464262147/10000000000000:ℚ),(100362800063/2500000000000:ℚ)⟩,⟨(191479276903/312500000000:ℚ),(1544751179971/2500000000000:ℚ)⟩,⟨(252715544229/2000000000000:ℚ),(654595587671/5000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(202154980523/10000000000000:ℚ),(50538745131/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4831557148859/10000000000000:ℚ),(608756282379/1250000000000:ℚ)⟩,⟨(6961842727/200000000000:ℚ),(45134955207/1250000000000:ℚ)⟩,⟨(3147273867959/5000000000000:ℚ),(6344696520673/10000000000000:ℚ)⟩,⟨(1180285919279/10000000000000:ℚ),(612161511681/5000000000000:ℚ)⟩,⟨(202154980523/10000000000000:ℚ),(50538745131/2500000000000:ℚ)⟩,⟨(176242821481/10000000000000:ℚ),(88121410741/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(1028393324671/2000000000000:ℚ),(2589706667149/5000000000000:ℚ)⟩,⟨(146984168097/5000000000000:ℚ),(76374786909/2500000000000:ℚ)⟩,⟨(1309794483163/2000000000000:ℚ),(1319333147841/2000000000000:ℚ)⟩,⟨(1059942169941/10000000000000:ℚ),(1101518053447/10000000000000:ℚ)⟩,⟨(176242821481/10000000000000:ℚ),(88121410741/5000000000000:ℚ)⟩,⟨(130953282509/10000000000000:ℚ),(13095328251/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5800202496591/10000000000000:ℚ),(4667816373/8000000000:ℚ)⟩,⟨(202496369609/10000000000000:ℚ),(42259337609/2000000000000:ℚ)⟩,⟨(7070723043463/10000000000000:ℚ),(1778215761143/2500000000000:ℚ)⟩,⟨(418057021129/5000000000000:ℚ),(1363204439/15625000000:ℚ)⟩,⟨(130953282509/10000000000000:ℚ),(13095328251/1000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(39428019263/5000000000000:ℚ),(5195873771/625000000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(458798769609/10000000000000:ℚ),(24184430643/500000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.cell (4186884826713/5000000000000:ℚ) (0:ℚ) (17480958417/5000000000000:ℚ))) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(883883476483/10000000000000:ℚ),(921418260807/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(1/16:ℝ),(1/8:ℝ),(1:ℝ),(89/250:ℝ),(2006318883/80000000000:ℝ),(26473681117/80000000000:ℝ),(279992614699/1000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(531056846887/2000000000000:ℚ),(663821058609/2500000000000:ℚ)⟩) (x:=(2940000000000/4738788919943:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2799926146989/10000000000000:ℚ),(279992614699/1000000000000:ℚ)⟩) (x:=(2940000000000/4738788919943:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (1/8:ℚ),(381/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(14890902159/10000000000000:ℚ),(15986812147/10000000000000:ℚ)⟩,⟨(10873014706307/10000000000000:ℚ),(1360382095209/1250000000000:ℚ)⟩,⟨(158836289697/10000000000000:ℚ),(21315749529/1250000000000:ℚ)⟩,⟨(10543529412177/10000000000000:ℚ),(5276633581417/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5684857271877/10000000000000:ℚ),(2842428635939/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(76373812251/2500000000000:ℚ),(6346900359/200000000000:ℚ)⟩,⟨(783425897969/1250000000000:ℚ),(3149716763201/5000000000000:ℚ)⟩,⟨(543102664897/5000000000000:ℚ),(1128337841599/10000000000000:ℚ)⟩,⟨(7428038143707/10000000000000:ℚ),(149319905811/200000000000:ℚ)⟩,⟨(5684857271877/10000000000000:ℚ),(2842428635939/5000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(465827825971/5000000000000:ℚ),(956092495293/10000000000000:ℚ)⟩,⟨(1898058041491/5000000000000:ℚ),(191822043193/500000000000:ℚ)⟩,⟨(138023059547/625000000000:ℚ),(35410833159/156250000000:ℚ)⟩,⟨(5398920651353/10000000000000:ℚ),(5456271450823/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(1789835530469/10000000000000:ℚ),(178983553047/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(202222008343/1250000000000:ℚ),(825122427147/5000000000000:ℚ)⟩,⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(3137505099141/10000000000000:ℚ),(1600237434467/5000000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(1789835530469/10000000000000:ℚ),(178983553047/1000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.tangent ⟨⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(202222008343/1250000000000:ℚ),(825122427147/5000000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(3137505099141/10000000000000:ℚ),(1600237434467/5000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(691640671601/2000000000000:ℚ),(1749247468259/5000000000000:ℚ)⟩,⟨(1081006826647/10000000000000:ℚ),(1107563130081/10000000000000:ℚ)⟩,⟨(317995711081/625000000000:ℚ),(5147210941083/10000000000000:ℚ)⟩,⟨(1213762050973/5000000000000:ℚ),(497431861931/2000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩⟩) (.tangent ⟨⟨(259645445737/625000000000:ℚ),(1048582272763/2500000000000:ℚ)⟩,⟨(796142059149/10000000000000:ℚ),(818426647937/10000000000000:ℚ)⟩,⟨(5717783579241/10000000000000:ℚ),(2886420019649/5000000000000:ℚ)⟩,⟨(999080231089/5000000000000:ℚ),(2054090410509/10000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(2466830860823/5000000000000:ℚ),(2485916953699/5000000000000:ℚ)⟩,⟨(564296031907/10000000000000:ℚ),(291136679449/5000000000000:ℚ)⟩,⟨(159471894033/250000000000:ℚ),(3214114849227/5000000000000:ℚ)⟩,⟨(1605108712981/10000000000000:ℚ),(828122110433/5000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(130953282509/10000000000000:ℚ),(13095328251/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5800202496591/10000000000000:ℚ),(4667816373/8000000000:ℚ)⟩,⟨(23794701999/625000000000:ℚ),(98633540437/2500000000000:ℚ)⟩,⟨(7070723043463/10000000000000:ℚ),(1778215761143/2500000000000:ℚ)⟩,⟨(124952691523/1000000000000:ℚ),(1294881351377/10000000000000:ℚ)⟩,⟨(130953282509/10000000000000:ℚ),(13095328251/1000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(185035915813/10000000000000:ℚ),(193267440589/10000000000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(789486574137/10000000000000:ℚ),(824607746511/10000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.cell (4186884826713/5000000000000:ℚ) (0:ℚ) (17480958417/5000000000000:ℚ))) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(1/8:ℝ),(5/32:ℝ),(1:ℝ),(381/1000:ℝ),(2006318883/80000000000:ℝ),(28473681117/80000000000:ℝ),(2305694798883/10000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1084480881249/5000000000000:ℚ),(2168961762499/10000000000000:ℚ)⟩) (x:=(20000000000/34672033469:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1152847399441/5000000000000:ℚ),(2305694798883/10000000000000:ℚ)⟩) (x:=(20000000000/34672033469:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (5/32:ℚ),(201/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(14890902159/10000000000000:ℚ),(15986812147/10000000000000:ℚ)⟩,⟨(2358547944449/2000000000000:ℚ),(2953551787431/2500000000000:ℚ)⟩,⟨(158836289697/10000000000000:ℚ),(21315749529/1250000000000:ℚ)⟩,⟨(2774762287587/2500000000000:ℚ),(444770151519/400000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5684857271877/10000000000000:ℚ),(2842428635939/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(76373812251/2500000000000:ℚ),(6346900359/200000000000:ℚ)⟩,⟨(6926632492473/10000000000000:ℚ),(3477217915529/5000000000000:ℚ)⟩,⟨(543102664897/5000000000000:ℚ),(1128337841599/10000000000000:ℚ)⟩,⟨(7916151419969/10000000000000:ℚ),(3973963332033/5000000000000:ℚ)⟩,⟨(5684857271877/10000000000000:ℚ),(2842428635939/5000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.tangent ⟨⟨(622384153203/5000000000000:ℚ),(159173327999/1250000000000:ℚ)⟩,⟨(35686169331/100000000000:ℚ),(1804478679693/5000000000000:ℚ)⟩,⟨(2655505720333/10000000000000:ℚ),(1358279065591/5000000000000:ℚ)⟩,⟨(1038143107811/2000000000000:ℚ),(5249392522743/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(118869985807/625000000000:ℚ),(968334835521/5000000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(3477796156181/10000000000000:ℚ),(442667353381/1250000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(691640671601/2000000000000:ℚ),(1749247468259/5000000000000:ℚ)⟩,⟨(162831957101/1250000000000:ℚ),(1331944208439/10000000000000:ℚ)⟩,⟨(317995711081/625000000000:ℚ),(5147210941083/10000000000000:ℚ)⟩,⟨(136672068911/500000000000:ℚ),(22359194581/80000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩⟩) (.tangent ⟨⟨(259645445737/625000000000:ℚ),(1048582272763/2500000000000:ℚ)⟩,⟨(489936712709/5000000000000:ℚ),(502510802587/5000000000000:ℚ)⟩,⟨(5717783579241/10000000000000:ℚ),(2886420019649/5000000000000:ℚ)⟩,⟨(456086539831/2000000000000:ℚ),(2338959372041/10000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(2466830860823/5000000000000:ℚ),(2485916953699/5000000000000:ℚ)⟩,⟨(142640154053/2000000000000:ℚ),(734044214821/10000000000000:ℚ)⟩,⟨(159471894033/250000000000:ℚ),(3214114849227/5000000000000:ℚ)⟩,⟨(931527536673/5000000000000:ℚ),(1917503255043/10000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(130953282509/10000000000000:ℚ),(13095328251/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5800202496591/10000000000000:ℚ),(4667816373/8000000000:ℚ)⟩,⟨(248989389671/5000000000000:ℚ),(514544667499/10000000000000:ℚ)⟩,⟨(7070723043463/10000000000000:ℚ),(1778215761143/2500000000000:ℚ)⟩,⟨(741177718091/5000000000000:ℚ),(765833923719/5000000000000:ℚ)⟩,⟨(130953282509/10000000000000:ℚ),(13095328251/1000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(32632445273/1250000000000:ℚ),(135825571563/5000000000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(982812469401/10000000000000:ℚ),(1022686656473/10000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.cell (4186884826713/5000000000000:ℚ) (36291721/500000000000:ℚ) (17480958417/5000000000000:ℚ))) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(38831578553/1000000000000:ℚ),(20527707419/500000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(5/32:ℝ),(3/16:ℝ),(1:ℝ),(201/500:ℝ),(2006318883/80000000000:ℝ),(30153681117/80000000000:ℝ),(1978839471239/10000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(369934072639/2000000000000:ℚ),(462417590799/2500000000000:ℚ)⟩) (x:=(140000000000/257024234283:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(989419735619/5000000000000:ℚ),(1978839471239/10000000000000:ℚ)⟩) (x:=(140000000000/257024234283:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R3

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (3/16:ℚ),(421/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(622384153203/5000000000000:ℚ),(159173327999/1250000000000:ℚ)⟩,⟨(4032636797151/10000000000000:ℚ),(4072787704643/10000000000000:ℚ)⟩,⟨(2655505720333/10000000000000:ℚ),(1358279065591/5000000000000:ℚ)⟩,⟨(140265627727/250000000000:ℚ),(5666487241243/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(1107974632233/5000000000000:ℚ),(1126339110339/5000000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(47912416529/125000000000:ℚ),(1948262244911/5000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(691640671601/2000000000000:ℚ),(1749247468259/5000000000000:ℚ)⟩,⟨(155125900021/1000000000000:ℚ),(395779432369/2500000000000:ℚ)⟩,⟨(317995711081/625000000000:ℚ),(5147210941083/10000000000000:ℚ)⟩,⟨(152739347713/500000000000:ℚ),(3117524144199/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩⟩) (.tangent ⟨⟨(259645445737/625000000000:ℚ),(1048582272763/2500000000000:ℚ)⟩,⟨(1188544961969/10000000000000:ℚ),(304120967121/2500000000000:ℚ)⟩,⟨(5717783579241/10000000000000:ℚ),(2886420019649/5000000000000:ℚ)⟩,⟨(2578538222577/10000000000000:ℚ),(263915144349/1000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(2466830860823/5000000000000:ℚ),(2485916953699/5000000000000:ℚ)⟩,⟨(1769950907/20000000000:ℚ),(908697321407/10000000000000:ℚ)⟩,⟨(159471894033/250000000000:ℚ),(3214114849227/5000000000000:ℚ)⟩,⟨(2137299208453/10000000000000:ℚ),(27432371967/125000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(130953282509/10000000000000:ℚ),(13095328251/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5800202496591/10000000000000:ℚ),(4667816373/8000000000:ℚ)⟩,⟨(635977414489/10000000000000:ℚ),(327691412571/5000000000000:ℚ)⟩,⟨(7070723043463/10000000000000:ℚ),(1778215761143/2500000000000:ℚ)⟩,⟨(866011798453/5000000000000:ℚ),(1784872374853/10000000000000:ℚ)⟩,⟨(130953282509/10000000000000:ℚ),(13095328251/1000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(70893671711/2000000000000:ℚ),(5744077507/156250000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(1193998681449/10000000000000:ℚ),(1238302182559/10000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10873014706307/10000000000000:ℚ),(1360382095209/1250000000000:ℚ)⟩,⟨(60674341489/10000000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(10543529412177/10000000000000:ℚ),(5276633581417/5000000000000:ℚ)⟩,⟨(38831578553/1000000000000:ℚ),(20527707419/500000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(1642375811/500000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(131390064883/5000000000000:ℚ),(55939066933/2000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(3/16:ℝ),(7/32:ℝ),(1:ℝ),(421/1000:ℝ),(2006318883/80000000000:ℝ),(31673681117/80000000000:ℝ),(1735622847129/10000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(201686120073/1250000000000:ℚ),(322697792117/2000000000000:ℚ)⟩) (x:=(2940000000000/5669588919943:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(216952855891/1250000000000:ℚ),(1735622847129/10000000000000:ℚ)⟩) (x:=(2940000000000/5669588919943:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R4

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (7/32:ℚ),(437/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(10873014706307/10000000000000:ℚ),(1360382095209/1250000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(10543529412177/10000000000000:ℚ),(5276633581417/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(622384153203/5000000000000:ℚ),(159173327999/1250000000000:ℚ)⟩,⟨(113333547497/250000000000:ℚ),(4572636055127/10000000000000:ℚ)⟩,⟨(2655505720333/10000000000000:ℚ),(1358279065591/5000000000000:ℚ)⟩,⟨(6044455866507/10000000000000:ℚ),(3048424036751/5000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(691640671601/2000000000000:ℚ),(1749247468259/5000000000000:ℚ)⟩,⟨(114258258497/625000000000:ℚ),(1862337590313/10000000000000:ℚ)⟩,⟨(317995711081/625000000000:ℚ),(5147210941083/10000000000000:ℚ)⟩,⟨(678263517107/2000000000000:ℚ),(3454771182029/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩⟩) (.tangent ⟨⟨(259645445737/625000000000:ℚ),(1048582272763/2500000000000:ℚ)⟩,⟨(355876329927/2500000000000:ℚ),(1454103022177/10000000000000:ℚ)⟩,⟨(5717783579241/10000000000000:ℚ),(2886420019649/5000000000000:ℚ)⟩,⟨(361525160561/1250000000000:ℚ),(2954368045057/10000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(5744077507/156250000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(535578402857/1000000000000:ℚ),(2696195342133/5000000000000:ℚ)⟩,⟨(465827825971/5000000000000:ℚ),(956092495293/10000000000000:ℚ)⟩,⟨(672098387899/1000000000000:ℚ),(6766921643001/10000000000000:ℚ)⟩,⟨(138023059547/625000000000:ℚ),(35410833159/156250000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(466775585161/10000000000000:ℚ),(482644045367/10000000000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(14225541643/100000000000:ℚ),(1470915185881/10000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10873014706307/10000000000000:ℚ),(1360382095209/1250000000000:ℚ)⟩,⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(10543529412177/10000000000000:ℚ),(5276633581417/5000000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(14890902159/10000000000000:ℚ),(15986812147/10000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(158836289697/10000000000000:ℚ),(21315749529/1250000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(7/32:ℝ),(1/4:ℝ),(1:ℝ),(437/1000:ℝ),(2006318883/80000000000:ℝ),(32953681117/80000000000:ℝ),(1561616199633/10000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1445350692783/10000000000000:ℚ),(90334418299/625000000000:ℚ)⟩) (x:=(420000000000/842672702849:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(97601012477/625000000000:ℚ),(1561616199633/10000000000000:ℚ)⟩) (x:=(420000000000/842672702849:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R5

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (1/4:ℚ),(451/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(2358547944449/2000000000000:ℚ),(2953551787431/2500000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(2774762287587/2500000000000:ℚ),(444770151519/400000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(622384153203/5000000000000:ℚ),(159173327999/1250000000000:ℚ)⟩,⟨(1014384440793/2000000000000:ℚ),(5109623288359/10000000000000:ℚ)⟩,⟨(2655505720333/10000000000000:ℚ),(1358279065591/5000000000000:ℚ)⟩,⟨(259682416843/400000000000:ℚ),(6540317809099/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(183671044129/625000000000:ℚ),(595651934671/2000000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(4587296321661/10000000000000:ℚ),(4648990709627/10000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1898058041491/5000000000000:ℚ),(191822043193/500000000000:ℚ)⟩,⟨(118869985807/625000000000:ℚ),(968334835521/5000000000000:ℚ)⟩,⟨(5398920651353/10000000000000:ℚ),(5456271450823/10000000000000:ℚ)⟩,⟨(3477796156181/10000000000000:ℚ),(442667353381/1250000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(535578402857/1000000000000:ℚ),(2696195342133/5000000000000:ℚ)⟩,⟨(1133964779541/10000000000000:ℚ),(1161216037039/10000000000000:ℚ)⟩,⟨(672098387899/1000000000000:ℚ),(6766921643001/10000000000000:ℚ)⟩,⟨(1251271480873/5000000000000:ℚ),(2562683667947/10000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(74931880803/1250000000000:ℚ),(309072374763/5000000000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(3257907861/19531250000:ℚ),(860027477601/5000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10873014706307/10000000000000:ℚ),(1360382095209/1250000000000:ℚ)⟩,⟨(76529200097/5000000000000:ℚ),(160198604209/10000000000000:ℚ)⟩,⟨(10543529412177/10000000000000:ℚ),(5276633581417/5000000000000:ℚ)⟩,⟨(10932742871/156250000000:ℚ),(732336476383/10000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(1/2048:ℚ),(5306322571/10000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(1/128:ℚ),(16980232227/2000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(1/4:ℝ),(9/32:ℝ),(1:ℝ),(451/1000:ℝ),(2006318883/80000000000:ℝ),(34073681117/80000000000:ℝ),(1428457485883/10000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1317205264003/10000000000000:ℚ),(329301316001/2500000000000:ℚ)⟩) (x:=(420000000000/871312702849:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(714228742941/5000000000000:ℚ),(1428457485883/10000000000000:ℚ)⟩) (x:=(420000000000/871312702849:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R6

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (9/32:ℚ),(93/200:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(3190047488969/2500000000000:ℚ),(2558908030627/2000000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(11666459388229/10000000000000:ℚ),(11697865282867/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(622384153203/5000000000000:ℚ),(159173327999/1250000000000:ℚ)⟩,⟨(353097208283/625000000000:ℚ),(2842428635939/5000000000000:ℚ)⟩,⟨(2655505720333/10000000000000:ℚ),(1358279065591/5000000000000:ℚ)⟩,⟨(1738324717701/2500000000000:ℚ),(3498373705771/5000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(3349988563371/10000000000000:ℚ),(3390194929079/10000000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(4986029489669/10000000000000:ℚ),(5045871522349/10000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1898058041491/5000000000000:ℚ),(191822043193/500000000000:ℚ)⟩,⟨(1107974632233/5000000000000:ℚ),(1126339110339/5000000000000:ℚ)⟩,⟨(5398920651353/10000000000000:ℚ),(5456271450823/10000000000000:ℚ)⟩,⟨(47912416529/125000000000:ℚ),(1948262244911/5000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(535578402857/1000000000000:ℚ),(2696195342133/5000000000000:ℚ)⟩,⟨(1362227770451/10000000000000:ℚ),(1392176434017/10000000000000:ℚ)⟩,⟨(672098387899/1000000000000:ℚ),(6766921643001/10000000000000:ℚ)⟩,⟨(2812341203513/10000000000000:ℚ),(1437085351243/5000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(753945746461/10000000000000:ℚ),(775509807239/10000000000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(965050555471/5000000000000:ℚ),(496326276633/2500000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10873014706307/10000000000000:ℚ),(1360382095209/1250000000000:ℚ)⟩,⟨(345266983/15625000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(10543529412177/10000000000000:ℚ),(5276633581417/5000000000000:ℚ)⟩,⟨(883883476483/10000000000000:ℚ),(921418260807/10000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(36291721/500000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(2903337683/1250000000000:ℚ),(25771638883/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(9/32:ℝ),(5/16:ℝ),(1:ℝ),(93/200:ℝ),(2006318883/80000000000:ℝ),(35193681117/80000000000:ℝ),(1310425330463/10000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1204031338931/10000000000000:ℚ),(301007834733/2500000000000:ℚ)⟩) (x:=(140000000000/299984234283:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(655212665231/5000000000000:ℚ),(1310425330463/10000000000000:ℚ)⟩) (x:=(140000000000/299984234283:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R7

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (5/16:ℚ),(61/125:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(861023249289/625000000000:ℚ),(691256839013/500000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(95669249921/78125000000:ℚ),(6144505235671/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(622384153203/5000000000000:ℚ),(159173327999/1250000000000:ℚ)⟩,⟨(783425897969/1250000000000:ℚ),(3149716763201/5000000000000:ℚ)⟩,⟨(2655505720333/10000000000000:ℚ),(1358279065591/5000000000000:ℚ)⟩,⟨(7428038143707/10000000000000:ℚ),(149319905811/200000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(1898058041491/5000000000000:ℚ),(191822043193/500000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(5398920651353/10000000000000:ℚ),(5456271450823/10000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1898058041491/5000000000000:ℚ),(191822043193/500000000000:ℚ)⟩,⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(5398920651353/10000000000000:ℚ),(5456271450823/10000000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(535578402857/1000000000000:ℚ),(2696195342133/5000000000000:ℚ)⟩,⟨(202222008343/1250000000000:ℚ),(825122427147/5000000000000:ℚ)⟩,⟨(672098387899/1000000000000:ℚ),(6766921643001/10000000000000:ℚ)⟩,⟨(3137505099141/10000000000000:ℚ),(1600237434467/5000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(465827825971/5000000000000:ℚ),(956092495293/10000000000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(138023059547/625000000000:ℚ),(35410833159/156250000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10873014706307/10000000000000:ℚ),(1360382095209/1250000000000:ℚ)⟩,⟨(76373812251/2500000000000:ℚ),(6346900359/200000000000:ℚ)⟩,⟨(10543529412177/10000000000000:ℚ),(5276633581417/5000000000000:ℚ)⟩,⟨(543102664897/5000000000000:ℚ),(1128337841599/10000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(0:ℚ),(1/10000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(0:ℚ),(1/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(5/16:ℝ),(3/8:ℝ),(1:ℝ),(61/125:ℝ),(2006318883/80000000000:ℝ),(37033681117/80000000000:ℝ),(228782660957/2000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1045103954189/10000000000000:ℚ),(104510395419/1000000000000:ℚ)⟩) (x:=(2940000000000/6629028919943:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(71494581549/625000000000:ℚ),(228782660957/2000000000000:ℚ)⟩) (x:=(2940000000000/6629028919943:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R8

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (3/8:ℚ),(131/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(3191783589139/2000000000000:ℚ),(1604140672323/1000000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(107512710371/80000000000:ℚ),(13508553030089/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(622384153203/5000000000000:ℚ),(159173327999/1250000000000:ℚ)⟩,⟨(3814187672561/5000000000000:ℚ),(3825468388847/5000000000000:ℚ)⟩,⟨(2655505720333/10000000000000:ℚ),(1358279065591/5000000000000:ℚ)⟩,⟨(2104379405551/2500000000000:ℚ),(8442412996077/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(2398911884289/5000000000000:ℚ),(483641777283/1000000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(6266545330387/10000000000000:ℚ),(789619228217/1250000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1898058041491/5000000000000:ℚ),(191822043193/500000000000:ℚ)⟩,⟨(3349988563371/10000000000000:ℚ),(3390194929079/10000000000000:ℚ)⟩,⟨(5398920651353/10000000000000:ℚ),(5456271450823/10000000000000:ℚ)⟩,⟨(4986029489669/10000000000000:ℚ),(5045871522349/10000000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(535578402857/1000000000000:ℚ),(2696195342133/5000000000000:ℚ)⟩,⟨(1107974632233/5000000000000:ℚ),(1126339110339/5000000000000:ℚ)⟩,⟨(672098387899/1000000000000:ℚ),(6766921643001/10000000000000:ℚ)⟩,⟨(47912416529/125000000000:ℚ),(1948262244911/5000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(1362227770451/10000000000000:ℚ),(1392176434017/10000000000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(2812341203513/10000000000000:ℚ),(1437085351243/5000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10873014706307/10000000000000:ℚ),(1360382095209/1250000000000:ℚ)⟩,⟨(106095616189/2000000000000:ℚ),(547747195471/10000000000000:ℚ)⟩,⟨(10543529412177/10000000000000:ℚ),(5276633581417/5000000000000:ℚ)⟩,⟨(1543208962749/10000000000000:ℚ),(199180798353/1250000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(1/2048:ℚ),(5306322571/10000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(1/128:ℚ),(16980232227/2000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(3/8:ℝ),(1/2:ℝ),(1:ℝ),(131/250:ℝ),(2006318883/80000000000:ℝ),(39913681117/80000000000:ℝ),(7318971793/78125000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(106101752643/1250000000000:ℚ),(169762804229/2000000000000:ℚ)⟩) (x:=(2940000000000/7144548919943:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(936828389503/10000000000000:ℚ),(7318971793/78125000000:ℚ)⟩) (x:=(2940000000000/7144548919943:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R9

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio105LowP0R10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨68,25,11,4,
  (1/2:ℚ),(121/200:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(622384153203/5000000000000:ℚ),(159173327999/1250000000000:ℚ)⟩,⟨(10873014706307/10000000000000:ℚ),(1360382095209/1250000000000:ℚ)⟩,⟨(2655505720333/10000000000000:ℚ),(1358279065591/5000000000000:ℚ)⟩,⟨(10543529412177/10000000000000:ℚ),(5276633581417/5000000000000:ℚ)⟩,⟨(1392398835857/5000000000000:ℚ),(556959534343/2000000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(39250991629/125000000000:ℚ),(198750650151/625000000000:ℚ)⟩,⟨(783425897969/1250000000000:ℚ),(3149716763201/5000000000000:ℚ)⟩,⟨(4784882789059/10000000000000:ℚ),(2422865068507/5000000000000:ℚ)⟩,⟨(7428038143707/10000000000000:ℚ),(149319905811/200000000000:ℚ)⟩,⟨(26387626281/250000000000:ℚ),(1055505051241/10000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(535578402857/1000000000000:ℚ),(2696195342133/5000000000000:ℚ)⟩,⟨(1898058041491/5000000000000:ℚ),(191822043193/500000000000:ℚ)⟩,⟨(672098387899/1000000000000:ℚ),(6766921643001/10000000000000:ℚ)⟩,⟨(5398920651353/10000000000000:ℚ),(5456271450823/10000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(115177282601/5000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(909014765393/1250000000000:ℚ),(7297432359929/10000000000000:ℚ)⟩,⟨(20008879613/78125000000:ℚ),(649869583241/2500000000000:ℚ)⟩,⟨(4082592630537/5000000000000:ℚ),(409680413189/500000000000:ℚ)⟩,⟨(4202890815121/10000000000000:ℚ),(1066452649421/2500000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(12829817137/2000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩⟩)) (.split (1/32:ℚ) (.tangent ⟨⟨(4788082081751/5000000000000:ℚ),(9580689497967/10000000000000:ℚ)⟩,⟨(202222008343/1250000000000:ℚ),(825122427147/5000000000000:ℚ)⟩,⟨(1216020846159/1250000000000:ℚ),(9732763934443/10000000000000:ℚ)⟩,⟨(3137505099141/10000000000000:ℚ),(1600237434467/5000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5306322571/10000000000000:ℚ)⟩,⟨(161072743/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩⟩) (.cell (10873014706307/10000000000000:ℚ) (673885305259/10000000000000:ℚ) (17480958417/5000000000000:ℚ)))) (.tangent ⟨⟨(20952224017973/10000000000000:ℚ),(21123851619829/10000000000000:ℚ)⟩,⟨(100173649963/10000000000000:ℚ),(105332759031/10000000000000:ℚ)⟩,⟨(15963599251789/10000000000000:ℚ),(16094363138917/10000000000000:ℚ)⟩,⟨(534259466473/10000000000000:ℚ),(561774714829/10000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(17480958417/5000000000000:ℚ)⟩,⟨(1517743605493/10000000000000:ℚ),(758871802747/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(68/25:ℝ),(11/4:ℝ),(21/200:ℝ),(47/100:ℝ),(1/2:ℝ),(1:ℝ),(1:ℝ),(121/200:ℝ),(2006318883/80000000000:ℝ),(46393681117/80000000000:ℝ),(313615785733/5000000000000:ℝ),(129092233413/437500000000000:ℝ),(2503911885861/1250000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(125394930187/5000000000000:ℚ),(2006318883/80000000000:ℚ)⟩) (x:=(21/179:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(279441397271/5000000000000:ℚ),(558882794543/10000000000000:ℚ)⟩) (x:=(420000000000/1186352702849:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(125446314293/2000000000000:ℚ),(313615785733/5000000000000:ℚ)⟩) (x:=(420000000000/1186352702849:ℚ)) (n:=8) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2503911885861/1250000000000:ℚ),(20031295086889/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=43) (d:=68) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5946035575013/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5946035575013/10000000000000:ℚ),(2973017787507/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=3) (d:=4) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio105LowP0R10

end

section

open Set HlawkaDualTwoLightJointPositiveRatio
open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaDualTwoLightRatio105LowGroupedVerified

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

private theorem select {p w u v : ℝ} (hP : p∈Icc (68/25:ℝ) (11/4:ℝ))
    (hHead : w≤(47/100:ℝ)) (hu : 0<u) (hv : 0<v) (hsum : u+v≤(21/200:ℝ)) :
    ∃ D : Window, D.Valid ∧ p∈Icc D.lo D.hi ∧ w≤D.head ∧ D.pair u v := by
  let r := lightRatio u v
  have rRange : r∈Ioc (0:ℝ) 1 := lightRatio_mem hu hv
  by_cases rUp0 : r≤(1/16:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R0.profile,HlawkaDualTwoLightRatio105LowP0R0.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R0.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R0.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R0.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R0.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio105LowP0R0.profile] using rUp0⟩⟩⟩
  by_cases rUp1 : r≤(1/8:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R1.profile,HlawkaDualTwoLightRatio105LowP0R1.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R1.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R1.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R1.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R1.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio105LowP0R1.profile] using rUp1⟩⟩⟩
  by_cases rUp2 : r≤(5/32:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R2.profile,HlawkaDualTwoLightRatio105LowP0R2.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R2.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R2.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R2.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R2.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio105LowP0R2.profile] using rUp2⟩⟩⟩
  by_cases rUp3 : r≤(3/16:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R3.profile,HlawkaDualTwoLightRatio105LowP0R3.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R3.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R3.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R3.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R3.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio105LowP0R3.profile] using rUp3⟩⟩⟩
  by_cases rUp4 : r≤(7/32:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R4.profile,HlawkaDualTwoLightRatio105LowP0R4.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R4.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R4.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R4.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R4.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio105LowP0R4.profile] using rUp4⟩⟩⟩
  by_cases rUp5 : r≤(1/4:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R5.profile,HlawkaDualTwoLightRatio105LowP0R5.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R5.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R5.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R5.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R5.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R5.profile] using (le_of_not_ge rUp4),by simpa [HlawkaDualTwoLightRatio105LowP0R5.profile] using rUp5⟩⟩⟩
  by_cases rUp6 : r≤(9/32:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R6.profile,HlawkaDualTwoLightRatio105LowP0R6.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R6.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R6.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R6.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R6.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R6.profile] using (le_of_not_ge rUp5),by simpa [HlawkaDualTwoLightRatio105LowP0R6.profile] using rUp6⟩⟩⟩
  by_cases rUp7 : r≤(5/16:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R7.profile,HlawkaDualTwoLightRatio105LowP0R7.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R7.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R7.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R7.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R7.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R7.profile] using (le_of_not_ge rUp6),by simpa [HlawkaDualTwoLightRatio105LowP0R7.profile] using rUp7⟩⟩⟩
  by_cases rUp8 : r≤(3/8:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R8.profile,HlawkaDualTwoLightRatio105LowP0R8.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R8.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R8.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R8.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R8.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R8.profile] using (le_of_not_ge rUp7),by simpa [HlawkaDualTwoLightRatio105LowP0R8.profile] using rUp8⟩⟩⟩
  by_cases rUp9 : r≤(1/2:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio105LowP0R9.profile,HlawkaDualTwoLightRatio105LowP0R9.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R9.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R9.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R9.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R9.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R9.profile] using (le_of_not_ge rUp8),by simpa [HlawkaDualTwoLightRatio105LowP0R9.profile] using rUp9⟩⟩⟩
  exact ⟨HlawkaDualTwoLightRatio105LowP0R10.profile,HlawkaDualTwoLightRatio105LowP0R10.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R10.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio105LowP0R10.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio105LowP0R10.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R10.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio105LowP0R10.profile] using (le_of_not_ge rUp9),by simpa [HlawkaDualTwoLightRatio105LowP0R10.profile] using rRange.2⟩⟩⟩

theorem scalar {p : ℝ} (hP : p∈Icc (68/25:ℝ) (11/4:ℝ))
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hW : ∑ i,w i=1) (hHead : w 0≤(47/100:ℝ))
    (hPair : w 2+w 3≤(21/200:ℝ) ∨ w 1+w 3≤(21/200:ℝ) ∨ w 2+w 1≤(21/200:ℝ)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  rcases hPair with lower|lower|lower
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 2) (hw 3) lower
    exact scalar_of_window sound span w hw hW head (.inl pair)
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 1) (hw 3) lower
    exact scalar_of_window sound span w hw hW head (.inr (.inl pair))
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 2) (hw 1) lower
    exact scalar_of_window sound span w hw hW head (.inr (.inr pair))


end HlawkaDualTwoLightRatio105LowGroupedVerified

end



open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction


theorem solution :
    ∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤(16/5:ℝ) →
      ∀ w : Fin 4 → ℝ,
        (∀ i, 0≤w i) → (∑ i,w i)=1 → w 0<1/2 →
        (∀ i, i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0) →
        ¬(w 1=w 2 ∧ w 2=w 3) →
        let q := p/(p-1)
        let K := cyclicConstant p
        let cap := w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
        cap < 2*(1-w 0) →
        (∀ i, cap < 1+2*w i) →
        ¬((11/4:ℝ)≤p ∧
          ((w 2+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 3≤1/20)) ∨
          (w 1+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 1+w 3≤1/20)) ∨
          (w 2+w 1≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 1≤1/20)))) →
        ¬(p<(11/4:ℝ) ∧
          (w 2+w 3≤1/100 ∨ w 1+w 3≤1/100 ∨ w 2+w 1≤1/100)) →
        ¬(p≤(11/4:ℝ) ∧
          ((w 2+w 3≤11/200 ∨ w 1+w 3≤11/200 ∨ w 2+w 1≤11/200) ∨
            ((197/400:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/25:ℝ)≤w i/(1-w 0)))) →
        ¬((p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧
          (∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0))) ∨
        ((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧
          ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0))) →
        ¬(p≤(11/4:ℝ) ∧ (47/100:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/50:ℝ)≤w i) →
        ¬(p≤(11/4:ℝ) ∧ ((w 2+w 3≤17/250 ∨ w 1+w 3≤17/250 ∨ w 2+w 1≤17/250) ∨
            (w 0≤47/100 ∧ (((w 2+w 3≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 2+w 3≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 1+w 3≤2/25 ∧ (1/50:ℝ)≤w 1 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 1+w 3≤16/125 ∧ (1/25:ℝ)≤w 1 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 2+w 1≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 1) ∨
                  (w 2+w 1≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 1)))))) →
        (w 0≤47/100 ∧
          (((11/4:ℝ)≤p ∧ (w 2+w 3≤13/100 ∨ w 1+w 3≤13/100 ∨ w 2+w 1≤13/100)) ∨
           ((68/25:ℝ)≤p ∧ p≤11/4 ∧ (w 2+w 3≤21/200 ∨ w 1+w 3≤21/200 ∨ w 2+w 1≤21/200)))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp hpU320 w hw mass half hLight _ q K cap _ hCapW _ _ _ _ _ _ cut
  obtain ⟨hHead,small⟩ := cut
  have hp₀ := HlawkaDualTwoLightActivationScalar.activation_lower.trans hp
  have hp₁ : 1<p := by linarith only [hp₀]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp₁])).2 (by linarith)
  have hK := one_le_cyclicConstant hp₁
  have hinv : 1/cyclicConstant p≤1 := (div_le_iff₀ (zero_lt_one.trans_le hK)).2
    (by simpa only [one_mul] using hK)
  have positive := mul_nonneg (zero_le_one.trans hq)
    (mul_nonneg (show 0≤1-2*w 0 by linarith only [half]) (sub_nonneg.mpr hinv))
  have limit := HlawkaDualInterpolation.light_cap_lower hq hK (hw 0) half.le
  have cap_one : (1:ℝ)≤cap := (show (1:ℝ)≤1+(p/(p-1))*((1-2*w 0)*(1-1/cyclicConstant p)) by
    linarith only [positive]).trans limit
  have weights (i : Fin 4) : 0<w i := by linarith only [cap_one,hCapW i]
  rcases small with ⟨hpL, pairs⟩ | ⟨hpL, hpU, pairs⟩
  · exact HlawkaDualTwoLightRatio130GroupedVerified.scalar ⟨hpL,hpU320⟩ w weights mass hHead pairs
  · exact HlawkaDualTwoLightRatio105LowGroupedVerified.scalar ⟨hpL,hpU⟩ w weights mass hHead pairs



#print axioms solution
