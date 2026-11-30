-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_pair_068_balanced_128
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T03:30:34.774196+00:00
-- url     : https://prove2.me/submissions/893f4916-f6e0-4ec9-a754-301c7b6d1fe1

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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section
namespace HlawkaDualTwoLightActivation055
theorem coefficient_upper {p : ℝ} (hp : 2 < p) (hU : p ≤ 11/4) : p*(p-1)/2 ≤ 77/32 := by
  have h := mul_le_mul hU (show p-1≤7/4 by linarith only [hU])
    (show 0≤p-1 by linarith only [hp]) (by norm_num : (0:ℝ)≤11/4)
  nlinarith only [h]


end HlawkaDualTwoLightActivation055

end

section

namespace HlawkaDualTwoLightActivationBalanced

set_option autoImplicit false

private theorem upper_rpow (m n : ℕ) (hn : 0<n) {x y e : ℝ}
    (hx : 0≤x) (hy : 0≤y) (he : e*(n:ℝ)=(m:ℝ)) (h : x^m≤y^n) : x^e≤y := by
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hy (show 0<(n:ℝ) by exact_mod_cast hn)).1
  rw [← Real.rpow_mul hx,he,Real.rpow_natCast,Real.rpow_natCast]
  exact h

theorem rho_bounds {p ρ : ℝ} (hp : (27/10:ℝ)≤p) (hρ : 0<ρ) (hρU : ρ≤1/9) :
    ρ^(p-2)≤43/200 ∧ ρ^(p-1)≤3/125 := by
  have one := hρU.trans (by norm_num : (1/9:ℝ)≤1)
  have first : (1/9:ℝ)^(7/10:ℝ)≤43/200 :=
    upper_rpow 7 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have second : (1/9:ℝ)^(17/10:ℝ)≤3/125 :=
    upper_rpow 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨(Real.rpow_le_rpow_of_exponent_ge hρ one (show 7/10≤p-2 by linarith only [hp])).trans
      ((Real.rpow_le_rpow hρ.le hρU (by norm_num : (0:ℝ)≤7/10)).trans first),
    (Real.rpow_le_rpow_of_exponent_ge hρ one (show 17/10≤p-1 by linarith only [hp])).trans
      ((Real.rpow_le_rpow hρ.le hρU (by norm_num : (0:ℝ)≤17/10)).trans second)⟩

theorem total_cutoff_small {p : ℝ} (hp : (27/10:ℝ)≤p) : (17/100:ℝ)^p≤1/100 := by
  have base : (17/100:ℝ)^(27/10:ℝ)≤1/100 :=
    upper_rpow 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp).trans base

theorem total_cutoff_large {p : ℝ} (hp : p≤11/4) : (13/50:ℝ)≤(17/100:ℝ)^(p-2) := by
  have base : (13/50:ℝ)≤(17/100:ℝ)^(3/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ)≤13/50) (Real.rpow_nonneg (by norm_num) _)
      (by decide : (4:ℕ)≠0)).1
    rw [show ((17/100:ℝ)^(3/4:ℝ))^4=(17/100:ℝ)^3 by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (3/4:ℝ)*(4:ℕ)=(3:ℕ) by norm_num,
        Real.rpow_natCast]]
    norm_num
  exact base.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show p-2≤3/4 by linarith only [hp]))

theorem rho_power_080 {p ρ : ℝ} (hp : (27/10:ℝ)≤p) (hρ : 0<ρ) (hρU : ρ≤2/23) :
    ρ^(p-1)≤2/125 := by
  have base : (2/23:ℝ)^(17/10:ℝ)≤2/125 :=
    upper_rpow 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine (Real.rpow_le_rpow_of_exponent_ge hρ (hρU.trans (by norm_num))
    (show 17/10≤p-1 by linarith only [hp])).trans ?_
  exact (Real.rpow_le_rpow hρ.le hρU (by norm_num : (0:ℝ)≤17/10)).trans base

private theorem loss_endpoint_080 :
    (21/32:ℝ)*((7/4)/(177/500))^(8/3:ℝ)*(2/23:ℝ)^(23/12:ℝ)≤11/25 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (12:ℕ)≠0)).1
  rw [mul_pow,mul_pow,show (((7/4:ℝ)/(177/500))^(8/3:ℝ))^12=((7/4:ℝ)/(177/500))^32 by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (8/3:ℝ)*(12:ℕ)=(32:ℕ) by norm_num,
      Real.rpow_natCast],
    show (((2/23:ℝ)^(23/12:ℝ))^12)=(2/23:ℝ)^23 by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (23/12:ℝ)*(12:ℕ)=(23:ℕ) by norm_num,
        Real.rpow_natCast]]
  norm_num

private theorem loss_endpoint_100 :
    (21/32:ℝ)*((7/4)/(57/125))^(8/3:ℝ)*(1/9:ℝ)^(23/12:ℝ)≤11/25 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (12:ℕ)≠0)).1
  rw [mul_pow,mul_pow,show (((7/4:ℝ)/(57/125))^(8/3:ℝ))^12=((7/4:ℝ)/(57/125))^32 by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (8/3:ℝ)*(12:ℕ)=(32:ℕ) by norm_num,
      Real.rpow_natCast],
    show (((1/9:ℝ)^(23/12:ℝ))^12)=(1/9:ℝ)^23 by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (23/12:ℝ)*(12:ℕ)=(23:ℕ) by norm_num,
        Real.rpow_natCast]]
  norm_num

private theorem normalized_loss {p ρ R B : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hρ : 0<ρ) (hρU : ρ≤R) (r1 : R≤1) (b0 : 0<B)
    (hRatio : R*((7/4)/B)≤1)
    (hEnd : (21/32:ℝ)*((7/4)/B)^(8/3:ℝ)*R^(23/12:ℝ)≤11/25) :
    let e := (2:ℝ)/(p-2)
    ((p-1)*(p-2)/2)*((p-1)/B)^e*ρ^(2-p+e)≤11/25 := by
  let e := (2:ℝ)/(p-2)
  let a := (p-1)/B
  let aMax := (7/4)/B
  let c := (p-1)*(p-2)/2
  change c*a^e*ρ^(2-p+e)≤11/25
  have hP : 2<p := by linarith only [hp₀]
  have r0 : 0<R := hρ.trans_le hρU
  have a0 : 0<a := div_pos (by linarith only [hP]) b0
  have aM : a≤aMax := div_le_div_of_nonneg_right (by linarith only [hp₁]) b0.le
  have e0 : (8/3:ℝ)≤e := by
    apply (le_div_iff₀ (show 0<p-2 by linarith only [hP])).2
    linarith only [hp₁]
  have exp : 0≤2-p+e := by linarith only [hp₁,e0]
  have c0 : 0≤c := div_nonneg (mul_nonneg (by linarith only [hP]) (by linarith only [hP])) (by norm_num)
  have cBound : c≤21/32 := by
    have this := mul_le_mul (show p-1≤7/4 by linarith only [hp₁])
      (show p-2≤3/4 by linarith only [hp₁]) (show 0≤p-2 by linarith only [hP]) (by norm_num)
    dsimp [c]
    linarith only [this]
  have repr : a^e*R^(2-p+e)=R^(2-p)*(R*a)^e := by
    rw [Real.mul_rpow r0.le a0.le,Real.rpow_add r0]
    ring
  have repMax : R^(-3/4:ℝ)*(R*aMax)^(8/3:ℝ)=aMax^(8/3:ℝ)*R^(23/12:ℝ) := by
    rw [Real.mul_rpow r0.le (a0.le.trans aM),←mul_assoc,←Real.rpow_add r0]
    norm_num <;> ring
  have bndR := Real.rpow_le_rpow_of_exponent_ge r0 r1 (show (-3/4:ℝ)≤2-p by linarith only [hp₁])
  have ratioBound : (R*a)^e≤(R*aMax)^(8/3:ℝ) := by
    refine (Real.rpow_le_rpow (mul_nonneg r0.le a0.le) (mul_le_mul_of_nonneg_left aM r0.le)
      (by linarith only [e0])).trans ?_
    exact Real.rpow_le_rpow_of_exponent_ge (mul_pos r0 (a0.trans_le aM)) hRatio e0
  calc
    _ ≤ c*(a^e*R^(2-p+e)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hρU exp)
        (mul_nonneg c0 (Real.rpow_nonneg a0.le _))
    _ = c*(R^(2-p)*(R*a)^e) := by rw [repr]
    _ ≤ (21/32)*(R^(-3/4:ℝ)*(R*aMax)^(8/3:ℝ)) := mul_le_mul cBound
      (mul_le_mul bndR ratioBound (Real.rpow_nonneg (mul_nonneg r0.le a0.le) _)
        (Real.rpow_nonneg r0.le _))
      (mul_nonneg (Real.rpow_nonneg r0.le _) (Real.rpow_nonneg (mul_nonneg r0.le a0.le) _)) (by norm_num)
    _ = (21/32)*aMax^(8/3:ℝ)*R^(23/12:ℝ) := by rw [repMax]; ring
    _ ≤ _ := hEnd

private theorem small_loss_of_endpoint {p ρ R B : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hρU : ρ≤R) (hR : R≤1) (B0 : 0<B)
    (hRatio : R*((7/4)/B)≤1)
    (hEnd : (21/32:ℝ)*((7/4)/B)^(8/3:ℝ)*R^(23/12:ℝ)≤11/25) :
    let C := p*(p-1)/2
    (1-2/p)*C*(2*C/(p*(B*ρ^(1-p))))^(2/(p-2))≤(11/25)*ρ^p := by
  dsimp only
  let e := (2:ℝ)/(p-2)
  let C := p*(p-1)/2
  change (1-2/p)*C*(2*C/(p*(B*ρ^(1-p))))^e≤(11/25)*ρ^p
  have hp : 2<p := by linarith only [hp₀]
  have p0 : 0<p := by linarith only [hp]
  have coeff : (1-2/p)*C=(p-1)*(p-2)/2 := by dsimp [C]; field_simp [p0.ne'] <;> ring
  have quotient : 2*C/(p*(B*ρ^(1-p)))=((p-1)/B)*ρ^(p-1) := by
    rw [show 1-p=-(p-1) by ring,Real.rpow_neg hρ.le]
    dsimp only [C]
    field_simp [p0.ne',B0.ne',(Real.rpow_pos_of_pos hρ (p-1)).ne'] <;> ring
  have exp : (p-1)*e=(2-p+e)+p := by
    dsimp [e]
    field_simp [show p-2≠0 by linarith only [hp]]
    ring
  rw [coeff,quotient,Real.mul_rpow (div_nonneg (by linarith only [hp]) B0.le) (Real.rpow_nonneg hρ.le _),
    ← Real.rpow_mul hρ.le,exp,Real.rpow_add hρ,← mul_assoc]
  simpa only [mul_assoc,e] using
    mul_le_mul_of_nonneg_right (normalized_loss hp₀ hp₁ hρ hρU hR B0 hRatio hEnd) (Real.rpow_nonneg hρ.le p)

theorem small_light_loss_080 {p ρ : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hρ : 0<ρ) (hρU : ρ≤2/23) :
    let C := p*(p-1)/2
    (1-2/p)*C*(2*C/(p*((177/500)*ρ^(1-p))))^(2/(p-2))≤(11/25)*ρ^p :=
  small_loss_of_endpoint hp₀ hp₁ hρ hρU (by norm_num) (by norm_num) (by norm_num) loss_endpoint_080

theorem small_light_loss_100 {p ρ : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hρ : 0<ρ) (hρU : ρ≤1/9) :
    let C := p*(p-1)/2
    (1-2/p)*C*(2*C/(p*((57/125)*ρ^(1-p))))^(2/(p-2))≤(11/25)*ρ^p :=
  small_loss_of_endpoint hp₀ hp₁ hρ hρU (by norm_num) (by norm_num) (by norm_num) loss_endpoint_100


end HlawkaDualTwoLightActivationBalanced

end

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

namespace HlawkaDualPairQuadratic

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

/-- Keep the exact power coefficient when integrating the upper Taylor remainder. -/
theorem remainder_upper {p b h : ℝ} (hp : 2<p) (hp₁ : p≤3) :
    divergence p b h≤(p*(p-1)/2)*|b|^(p-2)*h^2+|h|^p := by
  let C := p*(p-1)*h^2*|b|^(p-2)
  let U := |h|^p
  have e₀ : 0≤p-2 := by linarith only [hp]
  have e₁ : p-2≤1 := by linarith only [hp₁]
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
    have split := Real.rpow_add_le_add_rpow (abs_nonneg b) (mul_nonneg (abs_nonneg h) hs.1) e₀ e₁
    rw [Real.mul_rpow (abs_nonneg h) hs.1] at split
    have scaled := mul_le_mul_of_nonneg_left (bnd.trans split) (mul_nonneg (sub_nonneg.mpr hs.2) hC)
    change remainderIntegrand p b h s≤C*(1-s)+U*weight p s
    unfold remainderIntegrand weight
    dsimp only [C,U]
    nlinarith only [scaled,congrArg (fun q : ℝ ↦ (1-s)*p*(p-1)*s^(p-2)*q) factor])
  rw [← divergence_integral hp, intervalIntegral.integral_add c₁ c₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,basic_integral,
    weight_integral hp.le] at bound
  dsimp only [C,U] at bound
  nlinarith only [bound]


end HlawkaDualPairQuadratic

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

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualInterpolation HlawkaTwoPlusTwo

namespace HlawkaDualTwoLightActivation055

set_option autoImplicit false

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

private theorem perspective_quadratic {p b m u : ℝ} (hp : 2 < p) (hm : 0 < m) :
    ((p/2)*|b|^(p-2)*u^2)/m ≤ perspective (divergence p b) m u := by
  have h := mul_le_mul_of_nonneg_left (divergence_sharp_quadratic (b:=b) (h:=u/m) hp) hm.le
  have identity : m*((p/2)*|b|^(p-2)*(u/m)^2) = ((p/2)*|b|^(p-2)*u^2)/m := by
    field_simp [hm.ne'] <;> ring
  rwa [identity] at h

private theorem perspective_bregman {p b m u : ℝ} (hp : 2 < p) (hm : 0 < m) :
    (2:ℝ)^(2-p)*m^(1-p)*|u|^p ≤ perspective (divergence p b) m u := by
  have power := power_bregman (a:=b) (b:=b+u/m) hp
  rw [show b+u/m-b=u/m by ring] at power
  have bound : (2:ℝ)^(2-p)*|u/m|^p ≤ divergence p b (u/m) := by
    unfold divergence
    linarith only [power]
  have identity : m*((2:ℝ)^(2-p)*|u/m|^p) = (2:ℝ)^(2-p)*m^(1-p)*|u|^p := by
    rw [abs_div, abs_of_pos hm, Real.div_rpow (abs_nonneg _) hm.le,
      Real.rpow_sub hm, Real.rpow_one]
    ring
  have scaled := mul_le_mul_of_nonneg_left bound hm.le
  rwa [identity] at scaled

private theorem mean_negative_power {r δ : ℝ} (hr : r ≤ 0) (hδ : |δ| < 1) :
    2 ≤ (1+δ)^r+(1-δ)^r := by
  have plus := negative_power_tangent hr (show 0<1+δ by linarith only [(abs_lt.mp hδ).1]) one_pos
  have minus := negative_power_tangent hr (show 0<1-δ by linarith only [(abs_lt.mp hδ).2]) one_pos
  simp only [Real.one_rpow] at plus minus
  linarith only [plus, minus]

theorem heavy_bounds {p b δ u : ℝ} (hp : 2 < p) (hδ : |δ| < 1) :
    (p/2)*|b|^(p-2)*u^2 ≤ heavy (divergence p b) δ u ∧
    (2:ℝ)^(2-p)*|u|^p ≤ heavy (divergence p b) δ u := by
  have hplus : 0 < 1+δ := by linarith only [(abs_lt.mp hδ).1]
  have hminus : 0 < 1-δ := by linarith only [(abs_lt.mp hδ).2]
  have hQplus := perspective_quadratic (b:=b) (u:=u) hp hplus
  have hQminus := perspective_quadratic (b:=b) (u:=-u) hp hminus
  rw [neg_sq] at hQminus
  have hRecip := mean_negative_power (r:=-1) (by norm_num) hδ
  rw [Real.rpow_neg_one, Real.rpow_neg_one, ← one_div, ← one_div] at hRecip
  have hQ := mul_le_mul_of_nonneg_left hRecip
    (show 0≤(p/2)*|b|^(p-2)*u^2 by positivity)
  have hPplus := perspective_bregman (b:=b) (u:=u) hp hplus
  have hPminus := perspective_bregman (b:=b) (u:=-u) hp hminus
  rw [abs_neg] at hPminus
  have hP := mul_le_mul_of_nonneg_left (mean_negative_power (r:=1-p) (by linarith) hδ)
    (show 0≤(2:ℝ)^(2-p)*|u|^p by positivity)
  unfold heavy
  constructor <;> simp only [div_eq_mul_inv, one_mul] at * <;>
    nlinarith only [hQplus,hQminus,hQ,hPplus,hPminus,hP]

theorem light_quadratic {p b η V : ℝ} (hp : 2 < p) (hη : |η| < 1) :
    let ε := 1-|η|
    (p/4)*ε*|b|^(p-2)*(V/ε)^2 ≤ heavy (divergence p b) η V := by
  let ε := 1-|η|
  have hε : 0 < ε := sub_pos.mpr hη
  have identity : (p/4)*ε*|b|^(p-2)*(V/ε)^2 = ((p/2)*|b|^(p-2)*V^2)/ε/2 := by
    field_simp [hε.ne'] <;> ring
  change (p/4)*ε*|b|^(p-2)*(V/ε)^2 ≤ _
  rw [identity]
  unfold heavy
  rcases le_or_gt 0 η with h | h
  · have mass : 1-η = ε := by simp [ε,abs_of_nonneg h]
    have other : 0 ≤ perspective (divergence p b) (1+η) V :=
      mul_nonneg (by linarith) (divergence_nonneg hp)
    have bound := perspective_quadratic (b:=b) (u:=-V) hp hε
    rw [neg_sq] at bound
    rw [mass]
    linarith only [other,bound]
  · have mass : 1+η = ε := by simp [ε,abs_of_neg h]
    have other : 0 ≤ perspective (divergence p b) (1-η) (-V) :=
      mul_nonneg (by linarith) (divergence_nonneg hp)
    have bound := perspective_quadratic (b:=b) (u:=V) hp hε
    rw [mass]
    linarith only [other,bound]

theorem paired_upper {p b δ v : ℝ} (hp : 2 < p) (hp₁ : p ≤ 3) :
    paired (divergence p b) δ 0 v ≤ (p*(p-1)/2)*|b|^(p-2)*v^2+|v|^p := by
  have plus := HlawkaDualPairQuadratic.remainder_upper (b:=b) (h:=v) hp hp₁
  have minus := HlawkaDualPairQuadratic.remainder_upper (b:=b) (h:=-v) hp hp₁
  rw [abs_neg, neg_sq] at minus
  simp [paired,heavy,perspective]
  linarith only [plus,minus]


end HlawkaDualTwoLightActivation055

end

section

open HlawkaDualTwoLightPower HlawkaTwoPlusTwo

namespace HlawkaDualTwoLightActivationBalanced

set_option autoImplicit false

private theorem shape {p θ : ℝ} (hp : (27/10:ℝ)≤p) (hθ : 0≤θ) (hT : θ≤1) :
    θ*(1-θ)^(p-2)≤(1/3:ℝ) := by
  let u := 1-θ
  have hu : 0≤u := sub_nonneg.mpr hT
  have hu1 : u≤1 := by dsimp [u]; linarith only [hθ]
  have relax := Real.rpow_le_rpow_of_exponent_ge' hu hu1 (by norm_num : (0:ℝ)≤2/3)
    (show (2/3:ℝ)≤p-2 by linarith only [hp])
  refine (mul_le_mul_of_nonneg_left relax hθ).trans ?_
  apply (pow_le_pow_iff_left₀ (mul_nonneg hθ (Real.rpow_nonneg hu _)) (by norm_num)
    (by decide : (3:ℕ)≠0)).1
  have power : (u^(2/3:ℝ))^3=u^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hu,show (2/3:ℝ)*(3:ℕ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  rw [mul_pow,power]
  have cube : θ^3≤θ^2 := by nlinarith only [mul_nonneg (sq_nonneg θ) hu]
  have sq : θ^2≤θ := by nlinarith only [mul_nonneg hθ hu]
  have fact : 108/3125-θ^3*u^2=(5*θ-3)^2*(100*θ^2+40*θ+12-125*θ^3)/3125 := by
    dsimp [u]
    ring
  have nonneg : 0≤100*θ^2+40*θ+12-125*θ^3 := by linarith only [cube,sq,hθ]
  have r := div_nonneg (mul_nonneg (sq_nonneg (5*θ-3)) nonneg) (by norm_num : (0:ℝ)≤3125)
  rw [←fact] at r
  linarith only [r]

private theorem delta_power {ρ θ δ r : ℝ} (hr : 2≤r) (hρ : 0<ρ) (hθ : 0≤θ) (hT : θ≤1)
    (hδ : |δ|=(1-θ)*ρ) : |δ|^r≤(1-θ)^2*ρ^r := by
  have u := sub_nonneg.mpr hT
  have h := Real.rpow_le_rpow_of_exponent_ge' u (by linarith only [hθ] : 1-θ≤1)
    (by norm_num : (0:ℝ)≤2) hr
  rw [Real.rpow_two] at h
  rw [hδ,Real.mul_rpow u hρ.le]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hρ.le _)

private theorem complete_linear {p X U δ ell : ℝ} (hp : 2<p) :
    ell*p*|δ|^(p-1)*|X|^(p-1)*|U| ≤
      (4/125)*|X|^(p-2)*U^2+((ell*p)^2/(4*(4/125)))*|δ|^(2*p-2)*|X|^p := by
  let a := |X|^((p-2)/2)*|U|
  let b := ell*p*|δ|^(p-1)*|X|^(p/2)
  have power : |X|^((p-2)/2)*|X|^(p/2)=|X|^(p-1) := by
    rw [←Real.rpow_add_of_nonneg (abs_nonneg X) (by linarith only [hp]) (by linarith only [hp]),
      show (p-2)/2+p/2=p-1 by ring]
  have prod : a*b=ell*p*|δ|^(p-1)*|X|^(p-1)*|U| := by rw [←power]; dsimp [a,b]; ring
  have aSq : a^2=|X|^(p-2)*U^2 := by
    dsimp [a]
    rw [mul_pow,sq_abs,←Real.rpow_two,←Real.rpow_mul (abs_nonneg X),show (p-2)/2*2=p-2 by ring]
  have dSq : (|δ|^(p-1))^2=|δ|^(2*p-2) := by
    rw [←Real.rpow_two,←Real.rpow_mul (abs_nonneg δ),show (p-1)*2=2*p-2 by ring]
  have xSq : (|X|^(p/2))^2=|X|^p := by
    rw [←Real.rpow_two,←Real.rpow_mul (abs_nonneg X),show p/2*2=p by ring]
  have bSq : b^2=(ell*p)^2*|δ|^(2*p-2)*|X|^p := by dsimp [b]; rw [mul_pow,mul_pow,dSq,xSq]
  calc
    _ = a*b := prod.symm
    _ ≤ a*b+(4/125)*(a-b/(2*(4/125)))^2 :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = (4/125)*a^2+b^2/(4*(4/125)) := by ring
    _ = _ := by rw [aSq,bSq]; ring

theorem heavy_comparison {p X U δ ρ θ H : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hρU : ρ≤1/9)
    (hθ : 0≤θ) (hT : θ≤1) (hDominant : (3/5:ℝ)≤θ) (hδ : |δ|=(1-θ)*ρ)
    (hQuad : (p/2)*|X|^(p-2)*U^2≤H) (hPower : (13/20)*|U|^p≤H) :
    (29/50)*θ*|δ*X+U|^p≤H+(1-(7/200)*θ)*((29/50)*θ*ρ^p)*|X|^p := by
  let ell := (29/50:ℝ)*θ
  let C := p*(p-1)/2
  let E := (4/125:ℝ)
  let L := (29/50:ℝ)*p^2*ρ^(p-2)/(4*E)
  let u := 1-θ
  change ell*|δ*X+U|^p≤H+(1-(7/200)*θ)*(ell*ρ^p)*|X|^p
  have hp : 2<p := by linarith only [hp₀]
  have pp : 0<p := by linarith only [hp]
  have ell0 : 0≤ell := by dsimp [ell]; positivity
  have ellU : ell≤29/50 := by dsimp [ell]; linarith only [hT]
  have hC := HlawkaDualTwoLightActivation055.coefficient_upper hp hp₁
  have C0 : 0≤C := div_nonneg (mul_nonneg pp.le (by linarith only [hp])) (by norm_num)
  have er0 := Real.rpow_nonneg hρ.le (p-2)
  have θshape := shape hp₀ hθ hT
  have u0 : 0≤u := sub_nonneg.mpr hT
  have rhoE := (rho_bounds hp₀ hρ hρU).1
  have facBound : ell*C*|δ|^(p-2)+E≤(1/10)*(p/2) := by
    rw [hδ,Real.mul_rpow u0 hρ.le]
    have bulk := mul_le_mul hC rhoE er0 (by norm_num : (0:ℝ)≤77/32)
    have f := mul_le_mul θshape bulk (mul_nonneg C0 er0) (by norm_num : (0:ℝ)≤1/3)
    calc
      _ = (29/50)*(θ*(1-θ)^(p-2)*(p*(p-1)/2*ρ^(p-2)))+E := by dsimp [ell,C,u]; ring
      _ ≤ (29/50)*(1/3*(77/32*(43/200)))+E :=
        add_le_add (mul_le_mul_of_nonneg_left f (by norm_num)) (le_refl E)
      _ ≤ (1/10)*(27/20) := by norm_num [E]
      _ ≤ _ := by linarith only [hp₀]
  have eX := Real.rpow_nonneg (abs_nonneg X) (p-2)
  have pU := Real.rpow_nonneg (abs_nonneg U) p
  have upper := HlawkaDualPairQuadratic.remainder_upper (b:=δ*X) (h:=U) hp (by linarith only [hp₁])
  rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at upper
  have hSpendQ := mul_le_mul_of_nonneg_left hQuad (by norm_num : (0:ℝ)≤1/10)
  have hSpendP := mul_le_mul_of_nonneg_left hPower (by norm_num : (0:ℝ)≤9/10)
  have scalar := mul_le_mul_of_nonneg_right facBound (mul_nonneg eX (sq_nonneg U))
  have powerSpend := mul_le_mul_of_nonneg_right (show ell≤(9/10)*(13/20) by linarith only [ellU]) pU
  have paid : ell*divergence p (δ*X) U+E*|X|^(p-2)*U^2≤H := by
    change divergence p (δ*X) U≤C*(|δ|^(p-2)*|X|^(p-2))*U^2+|U|^p at upper
    calc
      _ ≤ ell*(C*(|δ|^(p-2)*|X|^(p-2))*U^2+|U|^p)+E*|X|^(p-2)*U^2 :=
        add_le_add (mul_le_mul_of_nonneg_left upper ell0) (le_refl _)
      _ = (ell*C*|δ|^(p-2)+E)*(|X|^(p-2)*U^2)+ell*|U|^p := by ring
      _ ≤ (1/10)*(p/2)*(|X|^(p-2)*U^2)+(9/10)*(13/20)*|U|^p := add_le_add scalar powerSpend
      _ ≤ _ := by nlinarith only [hSpendQ,hSpendP]
  have signedAbs : |signedPower (p-1) (δ*X)|=|δ|^(p-1)*|X|^(p-1) := by
    have exponent : 1<p-1 := by linarith only [hp]
    rw [HlawkaDualTwoLightActivation055.signedPower_factor exponent,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (δ*X)) _),mul_comm |δ*X|,
      ← Real.rpow_add_one' (abs_nonneg (δ*X)) (by linarith only [hp] : p-1-1+1≠0),
      show p-1-1+1=p-1 by ring,abs_mul,Real.mul_rpow (abs_nonneg δ) (abs_nonneg X)]
  have linear := le_abs_self (signedPower (p-1) (δ*X)*U)
  rw [abs_mul (signedPower (p-1) (δ*X)),signedAbs] at linear
  have scaled := mul_le_mul_of_nonneg_left linear (mul_nonneg ell0 pp.le)
  have completed := complete_linear (X:=X) (U:=U) (δ:=δ) (ell:=ell) hp
  have dp := delta_power hp.le hρ hθ hT hδ
  have dc := delta_power (show 2≤2*p-2 by linarith only [hp]) hρ hθ hT hδ
  have e : ρ^(2*p-2)=ρ^p*ρ^(p-2) := by rw [←Real.rpow_add hρ,show p+(p-2)=2*p-2 by ring]
  rw [e] at dc
  have pSq : p^2≤(11/4:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) (show 0≤p+11/4 by positivity)]
  have Lbound : L≤15/2 := by
    have h := mul_le_mul pSq rhoE er0 (sq_nonneg (11/4:ℝ))
    calc
      _ = ((29/50)/(4*E))*(p^2*ρ^(p-2)) := by dsimp [L]; ring
      _ ≤ ((29/50)/(4*E))*((11/4:ℝ)^2*(43/200)) :=
        mul_le_mul_of_nonneg_left h (by norm_num [E])
      _ ≤ _ := by norm_num [E]
  have shapeLoss : u^2*(1+L*θ)≤1-(7/200)*θ := by
    let v := (2/5:ℝ)
    have v0 : 0≤v := by norm_num [v]
    have hu : u≤v := by dsimp [u,v]; linarith only [hDominant]
    have hSum : u+v≤1 := by dsimp [v] at hu ⊢; linarith only [hu]
    have huSq : u^2≤v^2 := (pow_le_pow_iff_left₀ u0 (by norm_num [v])
      (by decide : (2:ℕ)≠0)).2 hu
    have gap : 0≤u+v-u^2-u*v-v^2 := by
      have range := mul_nonneg (add_nonneg u0 v0) (sub_nonneg.mpr hSum)
      nlinarith only [range,mul_nonneg u0 v0]
    have product := mul_nonneg (sub_nonneg.mpr hu) gap
    have shape : (u^2)*θ≤12/125 := by
      have eq : (v-u)*(u+v-u^2-u*v-v^2)=12/125-u^2*θ := by dsimp [u,v]; ring
      rw [eq] at product
      linarith only [product]
    have shapeScaled := mul_le_mul Lbound shape (mul_nonneg (sq_nonneg u) hθ) (by norm_num)
    dsimp [v] at huSq
    nlinarith only [shapeScaled,huSq,hT]
  have capCross : ((ell*p)^2/(4*E))*|δ|^(2*p-2)≤u^2*(L*θ)*(ell*ρ^p) := by
    calc
      _ ≤ ((ell*p)^2/(4*E))*(u^2*(ρ^p*ρ^(p-2))) :=
        mul_le_mul_of_nonneg_left dc (by dsimp [E]; positivity)
      _ = _ := by dsimp [ell,L]; ring
  have total : ell*|δ|^p+((ell*p)^2/(4*E))*|δ|^(2*p-2)≤(1-(7/200)*θ)*(ell*ρ^p) := by
    have left := mul_le_mul_of_nonneg_left dp ell0
    have right := mul_le_mul_of_nonneg_right shapeLoss (mul_nonneg ell0 (Real.rpow_nonneg hρ.le p))
    nlinarith only [left,capCross,right]
  have bind : ell*|δ*X+U|^p=ell*divergence p (δ*X) U+
      ell*p*signedPower (p-1) (δ*X)*U+ell*|δ|^p*|X|^p := by
    unfold divergence
    rw [abs_mul,Real.mul_rpow (abs_nonneg δ) (abs_nonneg X)]
    ring
  have rem := mul_le_mul_of_nonneg_right total (Real.rpow_nonneg (abs_nonneg X) p)
  dsimp only [E] at paid completed rem
  nlinarith only [bind,scaled,completed,paid,rem]


end HlawkaDualTwoLightActivationBalanced

end

section

open Set MeasureTheory HlawkaTwoPlusTwo HlawkaDualTwoLightPower HlawkaDualTwoLightIntegral

namespace HlawkaDualTwoLightActivation068

set_option autoImplicit false

private noncomputable def lowerFourth (x : ℝ) : ℝ := 1+x/4+5*x^2/32+15*x^3/128

private theorem lowerFourth_nonneg {x : ℝ} (hx : 0≤x) : 0≤lowerFourth x := by
  dsimp only [lowerFourth]
  positivity

private theorem fourth_bound {x : ℝ} (hx : 0≤x) : (1-x)*lowerFourth x^4≤1 := by
  apply sub_nonneg.mp
  have identity : 1-(1-x)*lowerFourth x^4 =
      x^4*(50625*x^9+219375*x^8+702000*x^7+2964000*x^6+6822400*x^5+14227200*x^4+
        35143680*x^3+44728320*x^2+61341696*x+102236160)/268435456 := by
    unfold lowerFourth
    ring
  rw [identity]
  positivity

private theorem lower_power {y e : ℝ} (hy : 0≤y) (hY : y≤1) (he : 0≤e) :
    y^(e+1/4)*lowerFourth (1-y)≤y^e := by
  have ppos := lowerFourth_nonneg (sub_nonneg.mpr hY)
  have yPow : (y^(1/4:ℝ))^4=y := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hy]
    norm_num
  have via : (y^(1/4:ℝ)*lowerFourth (1-y))^4≤(1:ℝ)^4 := by
    rw [mul_pow,yPow,one_pow]
    simpa only [sub_sub_cancel] using fourth_bound (sub_nonneg.mpr hY)
  have h := (pow_le_pow_iff_left₀ (mul_nonneg (Real.rpow_nonneg hy _) ppos) zero_le_one
    (by decide : (4:ℕ)≠0)).1 via
  have scaled := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hy e)
  rw [← mul_assoc,← Real.rpow_add_of_nonneg hy he (by norm_num : (0:ℝ)≤1/4),mul_one] at scaled
  exact scaled

private noncomputable def poly (x : ℝ) : ℝ :=
  (1-x)^3*lowerFourth x+(27/10-x)*x^2*lowerFourth (1-x)-13/20

private theorem poly_nonneg {x : ℝ} (hx : 0≤x) (hX : x≤1) : 0≤poly x := by
  by_cases h : x≤1/4
  · let t := 4*x
    have t0 : 0≤t := by dsimp [t]; linarith only [hx]
    have t1 : 0≤1-t := by dsimp [t]; linarith only [h]
    have identity : poly x=7/20*(1-t)^5+5*(17/80)*t*(1-t)^4+
        10*(4741/40960)*t^2*(1-t)^3+10*(43061/819200)*t^3*(1-t)^2+
        5*(28603/1638400)*t^4*(1-t)+(7863/1310720)*t^5 := by
      dsimp [poly,lowerFourth,t]
      ring
    rw [identity]
    positivity
  by_cases h' : x≤3/10
  · let t := 20*(x-1/4)
    have t0 : 0≤t := by dsimp [t]; linarith only [le_of_not_ge h]
    have t1 : 0≤1-t := by dsimp [t]; linarith only [h']
    have identity : poly x=(7863/1310720)*(1-t)^5+5*(60739/16384000)*t*(1-t)^4+
        10*(96721/40960000)*t^2*(1-t)^3+10*(197221/102400000)*t^3*(1-t)^2+
        5*(121211/51200000)*t^4*(1-t)+(93527/25600000)*t^5 := by
      dsimp [poly,lowerFourth,t]
      ring
    rw [identity]
    positivity
  · let t := (10/7)*(x-3/10)
    have t0 : 0≤t := by dsimp [t]; linarith only [le_of_not_ge h']
    have t1 : 0≤1-t := by dsimp [t]; linarith only [hX]
    have identity : poly x=(93527/25600000)*(1-t)^5+5*(138607/6400000)*t*(1-t)^4+
        10*(2626547/12800000)*t^2*(1-t)^3+10*(149093/320000)*t^3*(1-t)^2+
        5*(1547/2000)*t^4*(1-t)+(21/20)*t^5 := by
      dsimp [poly,lowerFourth,t]
      ring
    rw [identity]
    positivity

private theorem crossing {p r : ℝ} (hp : (27/10:ℝ)≤p) (hP : p≤11/4) (hr : 0≤r) (hR : r≤1) :
    (13/20:ℝ)≤(1-r)^p+(p-r)*r^(p-1) := by
  have dr := sub_nonneg.mpr hR
  have dur : 1-r≤1 := by linarith only [hr]
  have base0 := Real.rpow_le_rpow_of_exponent_ge' dr dur (by linarith only [hp]) hP
  have base1 := Real.rpow_le_rpow_of_exponent_ge' hr hR (by linarith only [hp]) (show p-1≤7/4 by linarith only [hP])
  have lower0 := lower_power dr dur (by norm_num : (0:ℝ)≤11/4)
  have lower1 := lower_power hr hR (by norm_num : (0:ℝ)≤7/4)
  rw [show (11/4+1/4:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,show 1-(1-r)=r by ring] at lower0
  rw [show (7/4+1/4:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] at lower1
  have combine := mul_le_mul (sub_le_sub_right hp r) (lower1.trans base1)
    (mul_nonneg (sq_nonneg r) (lowerFourth_nonneg dr)) (by linarith only [hp,hR] : 0≤p-r)
  have total := add_le_add (lower0.trans base0) combine
  have polyBound := poly_nonneg hr hR
  unfold poly at polyBound
  linarith only [total,polyBound]

private theorem continuous_kernel {p : ℝ} (hp : 2<p) (b h : ℝ) : Continuous (remainderIntegrand p b h) := by
  unfold remainderIntegrand
  have power : Continuous (fun t : ℝ ↦ |b+h*t|^(p-2)) :=
    (show Continuous (fun t : ℝ ↦ |b+h*t|) by fun_prop).rpow_const (fun _ ↦ Or.inr (by linarith only [hp]))
  fun_prop

private theorem divergence_comparison {p b c : ℝ} (hp : 2<p)
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 1,|b+t|≤|c+t|) : divergence p b 1≤divergence p c 1 := by
  rw [divergence_integral hp,divergence_integral hp]
  refine intervalIntegral.integral_mono_on zero_le_one ((continuous_kernel hp b 1).intervalIntegrable ..)
    ((continuous_kernel hp c 1).intervalIntegrable ..) ?_
  intro t ht
  have power := Real.rpow_le_rpow (abs_nonneg _) (bound t ht) (by linarith only [hp] : 0≤p-2)
  have hC : 0≤p*(p-1) := mul_nonneg (by linarith only [hp]) (by linarith only [hp])
  simpa only [remainderIntegrand,one_pow,mul_one,one_mul,mul_assoc] using
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left power hC) (sub_nonneg.mpr ht.2)

private theorem at_one {p b : ℝ} (hp : (27/10:ℝ)≤p) (hP : p≤11/4) :
    (13/20:ℝ)≤divergence p b 1 := by
  have h : 2<p := by linarith only [hp]
  by_cases hb : 0≤b
  · have hc := divergence_comparison (b:=0) (c:=b) h (fun t ht ↦ by
      rw [zero_add,abs_of_nonneg ht.1,abs_of_nonneg (add_nonneg hb ht.1)]
      linarith only [hb])
    have origin : divergence p 0 1=1 := by
      simp [divergence,signedPower,Real.zero_rpow (by linarith only [h] : p≠0),
        Real.zero_rpow (by linarith only [h] : p-1≠0)]
    rw [origin] at hc
    linarith only [hc]
  by_cases hc : -1≤b
  · have form := crossing hp hP (neg_nonneg.mpr (le_of_not_ge hb)) (by linarith only [hc] : -b≤1)
    unfold divergence
    rw [abs_of_nonneg (by linarith only [hc] : 0≤b+1),abs_of_nonpos (le_of_not_ge hb),
      signedPower_of_nonpos (by linarith only [h] : 0<p-1) (le_of_not_ge hb),mul_one,
      show b+1=1-(-b) by ring]
    have power : (-b)^p=(-b)^(p-1)*(-b) := by
      convert Real.rpow_add_one' (neg_nonneg.mpr (le_of_not_ge hb))
        (show (p-1)+1≠0 by linarith only [h]) using 1 <;> ring
    rw [power]
    linarith only [form]
  · have divided := divergence_comparison (b:=-1) (c:=b) h (fun t ht ↦ by
      rw [abs_of_nonpos (by linarith only [ht.2] : -1+t≤0),
        abs_of_nonpos (by linarith only [ht.2,le_of_not_ge hc] : b+t≤0)]
      linarith only [le_of_not_ge hc])
    have endpoint : divergence p (-1) 1=p-1 := by
      rw [divergence,signedPower_of_nonpos (by linarith only [h] : 0<p-1) (by norm_num : (-1:ℝ)≤0)]
      norm_num [Real.zero_rpow (by linarith only [h] : p≠0),Real.one_rpow] <;> ring
    rw [endpoint] at divided
    linarith only [divided,hp]

private theorem scaled {p b h : ℝ} (hp : 2<p) (hh : h≠0) :
    divergence p b h=|h|^p*divergence p (b/h) 1 := by
  rw [divergence_integral hp,divergence_integral hp,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have form : b+h*t=h*(b/h+t) := by field_simp [hh] <;> ring
  have power := Real.rpow_add (abs_pos.mpr hh) (2:ℝ) (p-2)
  rw [show (2:ℝ)+ (p-2)=p by ring,Real.rpow_two,sq_abs] at power
  unfold remainderIntegrand
  rw [form,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),power]
  ring

theorem divergence_lower_65 {p b h : ℝ} (hp : (27/10:ℝ)≤p) (hP : p≤11/4) :
    (13/20)*|h|^p≤divergence p b h := by
  by_cases hz : h=0
  · subst h
    simp [divergence,Real.zero_rpow (by linarith only [hp] : p≠0)]
  rw [scaled (by linarith only [hp]) hz,mul_comm (13/20:ℝ)]
  exact mul_le_mul_of_nonneg_left (at_one hp hP) (Real.rpow_nonneg (abs_nonneg _) _)


end HlawkaDualTwoLightActivation068

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment HlawkaDualInterpolation

namespace HlawkaDualTwoLightActivation068

set_option autoImplicit false

private theorem perspective_power {p b m u : ℝ} (hp : (27/10:ℝ)≤p) (hP : p≤11/4) (hm : 0<m) :
    (13/20)*m^(1-p)*|u|^p≤perspective (divergence p b) m u := by
  have h := mul_le_mul_of_nonneg_left (divergence_lower_65 (b:=b) (h:=u/m) hp hP) hm.le
  unfold perspective
  rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le] at h
  have eq : m*((13/20)*(|u|^p/m^p))=(13/20)*m^(1-p)*|u|^p := by
    rw [Real.rpow_sub hm,Real.rpow_one]
    ring
  rwa [eq] at h

theorem heavy_power {p b δ u : ℝ} (hp : (27/10:ℝ)≤p) (hP : p≤11/4) (hδ : |δ|<1) :
    (13/20)*|u|^p≤heavy (divergence p b) δ u := by
  have hplus : 0<1+δ := by linarith only [(abs_lt.mp hδ).1]
  have hminus : 0<1-δ := by linarith only [(abs_lt.mp hδ).2]
  have r : (1:ℝ)-p≤0 := by linarith only [hp]
  have plus := negative_power_tangent r hplus one_pos
  have minus := negative_power_tangent r hminus one_pos
  simp only [Real.one_rpow] at plus minus
  have mean : (2:ℝ)≤(1+δ)^(1-p)+(1-δ)^(1-p) := by linarith only [plus,minus]
  have lo := perspective_power (b:=b) (u:=u) hp hP hplus
  have hi := perspective_power (b:=b) (u:=-u) hp hP hminus
  rw [abs_neg] at hi
  have paid := mul_le_mul_of_nonneg_left mean (show 0≤(13/20:ℝ)*|u|^p by positivity)
  unfold heavy
  nlinarith only [lo,hi,paid]

theorem light_power {p b η V : ℝ} (hp : (27/10:ℝ)≤p) (hP : p≤11/4) (hη : |η|<1) :
    (13/40)*(1-|η|)^(1-p)*|V|^p≤heavy (divergence p b) η V := by
  let ε := 1-|η|
  have hε : 0<ε := sub_pos.mpr hη
  have h : 2<p := by linarith only [hp]
  change (13/40)*ε^(1-p)*|V|^p≤_
  unfold heavy
  rcases le_or_gt 0 η with t|t
  · have eq : 1-η=ε := by simp [ε,abs_of_nonneg t]
    have lower := perspective_power (b:=b) (u:=-V) hp hP hε
    rw [abs_neg] at lower
    have plus : 0≤perspective (divergence p b) (1+η) V :=
      mul_nonneg (by linarith only [t]) (divergence_nonneg h)
    rw [eq]
    linarith only [lower,plus]
  · have eq : 1+η=ε := by simp [ε,abs_of_neg t]
    have lower := perspective_power (b:=b) (u:=V) hp hP hε
    have minus : 0≤perspective (divergence p b) (1-η) (-V) :=
      mul_nonneg (by linarith only [t]) (divergence_nonneg h)
    rw [eq]
    linarith only [lower,minus]


end HlawkaDualTwoLightActivation068

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightActivation068

namespace HlawkaDualTwoLightActivationBalanced

set_option autoImplicit false

private theorem mass_parts {η : ℝ} (hη : |η|<1) :
    0<1-η ∧ 0<1+η ∧ 0<1-|η| ∧ 0<1+|η| := by
  exact ⟨by linarith only [(abs_lt.mp hη).2],by linarith only [(abs_lt.mp hη).1],
    sub_pos.mpr hη,by linarith only [abs_nonneg η]⟩

private theorem mass_sum (f : ℝ→ℝ) (η : ℝ) :
    f (1+η)+f (1-η)=f (1+|η|)+f (1-|η|) := by
  rcases le_or_gt 0 η with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,show 1+(-η)=1-η by ring,show 1-(-η)=1+η by ring,add_comm]

private theorem perspective_power {p b m u : ℝ} (hp : (27/10:ℝ)≤p) (hP : p≤11/4) (hm : 0<m) :
    (13/20)*m^(1-p)*|u|^p≤perspective (divergence p b) m u := by
  have h := mul_le_mul_of_nonneg_left (divergence_lower_65 (b:=b) (h:=u/m) hp hP) hm.le
  unfold perspective
  rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le] at h
  have eq : m*((13/20)*(|u|^p/m^p))=(13/20)*m^(1-p)*|u|^p := by
    rw [Real.rpow_sub hm,Real.rpow_one]
    ring
  rwa [eq] at h

theorem light_power_both {p b η V : ℝ} (hp : (27/10:ℝ)≤p) (hP : p≤11/4) (hη : |η|<1) :
    let ε := 1-|η|
    let M := 1+|η|
    (13/40)*(1+(ε/M)^(p-1))*ε^(1-p)*|V|^p≤heavy (divergence p b) η V := by
  let ε := 1-|η|
  let M := 1+|η|
  obtain ⟨minus,plus,hε,hM⟩ := mass_parts hη
  have h1 := perspective_power (b:=b) (u:=V) hp hP plus
  have h2 := perspective_power (b:=b) (u:=-V) hp hP minus
  rw [abs_neg] at h2
  have powers : (ε/M)^(p-1)*ε^(1-p)=M^(1-p) := by
    rw [Real.div_rpow hε.le hM.le,show 1-p=-(p-1) by ring,Real.rpow_neg hε.le,Real.rpow_neg hM.le]
    field_simp [(Real.rpow_pos_of_pos hε (p-1)).ne',(Real.rpow_pos_of_pos hM (p-1)).ne'] <;> ring
  have expand : (1+(ε/M)^(p-1))*ε^(1-p)=M^(1-p)+ε^(1-p) := by rw [add_mul,one_mul,powers,add_comm]
  have total : (1+η)^(1-p)+(1-η)^(1-p)=M^(1-p)+ε^(1-p) := mass_sum (fun x ↦ x^(1-p)) η
  change (13/40)*(1+(ε/M)^(p-1))*ε^(1-p)*|V|^p≤_
  rw [mul_assoc (13/40:ℝ),expand,←total]
  unfold heavy
  nlinarith only [h1,h2]

private theorem perspective_quadratic {p b m u : ℝ} (hp : 2<p) (hm : 0<m) :
    ((p/2)*|b|^(p-2)*u^2)/m≤perspective (divergence p b) m u := by
  have lower := HlawkaDualTwoLightActivation055.divergence_sharp_quadratic (b:=b) (h:=u/m) hp
  have h := mul_le_mul_of_nonneg_left lower hm.le
  have identity : m*((p/2)*|b|^(p-2)*(u/m)^2)=((p/2)*|b|^(p-2)*u^2)/m := by
    field_simp [hm.ne'] <;> ring
  rwa [identity] at h

theorem light_quadratic_both {p b η V : ℝ} (hp : 2<p) (hη : |η|<1) :
    let ε := 1-|η|
    let M := 1+|η|
    (p/4)*(1+ε/M)*ε*|b|^(p-2)*(V/ε)^2≤heavy (divergence p b) η V := by
  let ε := 1-|η|
  let M := 1+|η|
  obtain ⟨minus,plus,hε,hM⟩ := mass_parts hη
  have h1 := perspective_quadratic (b:=b) (u:=V) hp plus
  have h2 := perspective_quadratic (b:=b) (u:=-V) hp minus
  rw [neg_sq] at h2
  have eps_pos : 0<ε := hε
  have big_pos : 0<M := hM
  have recip : (1+ε/M)/ε=1/M+1/ε := by field_simp [eps_pos.ne',big_pos.ne'] <;> ring
  have total : 1/(1+η)+1/(1-η)=1/M+1/ε := mass_sum (fun x ↦ 1/x) η
  have identity : (p/4)*(1+ε/M)*ε*|b|^(p-2)*(V/ε)^2=
      ((p/2)*|b|^(p-2)*V^2/(1+η)+(p/2)*|b|^(p-2)*V^2/(1-η))/2 := by
    calc
      _ = (p/4)*((1+ε/M)/ε)*|b|^(p-2)*V^2 := by field_simp [eps_pos.ne'] <;> ring
      _ = _ := by rw [recip,←total]; ring
  change (p/4)*(1+ε/M)*ε*|b|^(p-2)*(V/ε)^2≤_
  rw [identity]
  unfold heavy
  linarith only [h1,h2]


end HlawkaDualTwoLightActivationBalanced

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

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment HlawkaDualTwoLightPositiveCap
open HlawkaDualTwoLightActivation055 (paired_upper coefficient_upper)

namespace HlawkaDualTwoLightActivationBalanced

set_option autoImplicit false

def PairRegion (ρ ratio : ℝ) : Prop :=
  (ρ≤2/23 ∧ (1/3:ℝ)≤ratio) ∨ (ρ≤1/9 ∧ (2/3:ℝ)≤ratio)

private theorem core_light_cost {p ρ δ η X G V B L J : ℝ}
    (hp : 2<p) (hP : p≤11/4) (hρ : 0<ρ) (hη : |η|<1) (hB : 0<B)
    (hPowerCap : ρ^(p-1)+B≤L) (hPowerSpend : ρ^(p-1)≤L/20) (hJ : 0≤J)
    (hQuadSpend : p*(p-1)/2≤(19/20)*(p/4)*J*(17/100:ℝ)^(p-2)/ρ)
    (hSmall : (1-2/p)*(p*(p-1)/2)*
      (2*(p*(p-1)/2)/(p*(B*ρ^(1-p))))^(2/(p-2))≤(11/25)*ρ^p)
    (power : L*(1-|η|)^(1-p)*|V|^p≤heavy (divergence p (-G)) η V)
    (quad : (p/4)*J*(1-|η|)*|G|^(p-2)*(V/(1-|η|))^2≤heavy (divergence p (-G)) η V) :
    let ε := 1-|η|
    let R := ρ^(1-p)*heavy (divergence p (-G)) η V
    let P := ε*paired (divergence p X) δ 0 (V/ε)
    P≤R+ε*(11/25)*ρ^p*|X|^p ∧ ((17/100)*ρ*|X|≤|G| → P≤R) := by
  let ε := 1-|η|
  let v := V/ε
  let R := ρ^(1-p)*heavy (divergence p (-G)) η V
  let P := ε*paired (divergence p X) δ 0 v
  let C := p*(p-1)/2
  change P≤R+ε*(11/25)*ρ^p*|X|^p ∧ ((17/100)*ρ*|X|≤|G| → P≤R)
  have C₀ : 0<C := div_pos (mul_pos (by linarith only [hp]) (by linarith only [hp])) (by norm_num)
  have pp : 0≤p := by linarith only [hp]
  have hE : 0<ε := sub_pos.mpr hη
  have exp : 0≤p-2 := by linarith only [hp]
  have rInv : 0<ρ^(1-p) := Real.rpow_pos_of_pos hρ _
  have pX := Real.rpow_nonneg (abs_nonneg X) (p-2)
  have powV := Real.rpow_nonneg (abs_nonneg v) p
  have pairUpper : P≤ε*(C*|X|^(p-2)*v^2+|v|^p) :=
    mul_le_mul_of_nonneg_left (paired_upper hp (by linarith only [hP])) hE.le
  have eV : ε^(1-p)*|V|^p=ε*|v|^p := by
    dsimp [v]
    rw [abs_div,abs_of_pos hE,Real.div_rpow (abs_nonneg _) hE.le,Real.rpow_sub hE,Real.rpow_one]
    ring
  have lightPower : L*ρ^(1-p)*ε*|v|^p≤R := by
    change L*ε^(1-p)*|V|^p≤_ at power
    rw [mul_assoc L,eV] at power
    have scaled := mul_le_mul_of_nonneg_left power rInv.le
    dsimp only [R]
    nlinarith only [scaled]
  have cancel : ρ^(p-1)*ρ^(1-p)=1 := by
    rw [←Real.rpow_add hρ,show (p-1)+(1-p)=0 by ring,Real.rpow_zero]
  constructor
  · have pay : 1+B*ρ^(1-p)≤L*ρ^(1-p) := by
      have bound := mul_le_mul_of_nonneg_right hPowerCap rInv.le
      rwa [add_mul,cancel] at bound
    have cost := mul_le_mul_of_nonneg_right pay (mul_nonneg hE.le powV)
    have maxLoss := scaled_quadratic_minus_power (X:=X) (v:=v) hp C₀ (mul_pos hB rInv)
    have loss := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg (abs_nonneg X) p)
    have err := mul_le_mul_of_nonneg_left (maxLoss.trans loss) hE.le
    nlinarith only [pairUpper,lightPower,cost,err]
  · intro hG
    have qScaled := mul_le_mul_of_nonneg_left quad rInv.le
    change _≤R at qScaled
    have hq := Real.rpow_le_rpow (by positivity : 0≤(17/100:ℝ)*ρ*|X|) hG exp
    rw [Real.mul_rpow (by positivity) (abs_nonneg X),Real.mul_rpow (by norm_num) hρ.le] at hq
    have nonneg : 0≤(19/20)*(p/4)*J*ρ^(1-p) := by positivity
    have pairCoeff := mul_le_mul_of_nonneg_left hq nonneg
    have identity : ((19/20)*(p/4)*J*ρ^(1-p))*
        ((17/100:ℝ)^(p-2)*ρ^(p-2)*|X|^(p-2)) =
      ((19/20)*(p/4)*J*(17/100:ℝ)^(p-2)/ρ)*|X|^(p-2) := by
      have e : ρ^(1-p)*ρ^(p-2)=1/ρ := by
        rw [←Real.rpow_add hρ,show 1-p+(p-2)=(-1:ℝ) by ring,Real.rpow_neg_one,one_div]
      calc
        _ = ((19/20)*(p/4)*J*(17/100:ℝ)^(p-2))*(ρ^(1-p)*ρ^(p-2))*|X|^(p-2) := by ring
        _ = _ := by rw [e]; ring
    rw [identity] at pairCoeff
    have lower := (mul_le_mul_of_nonneg_right hQuadSpend pX).trans pairCoeff
    have spending := mul_le_mul_of_nonneg_right lower (mul_nonneg hE.le (sq_nonneg v))
    have quadratic : C*|X|^(p-2)*(ε*v^2)≤(19/20)*R := by
      have reserve := mul_le_mul_of_nonneg_left qScaled (by norm_num : (0:ℝ)≤19/20)
      change _*( (p/4)*J*ε*|G|^(p-2)*v^2)≤R at qScaled
      change _*(_*( (p/4)*J*ε*|G|^(p-2)*v^2))≤_ at reserve
      dsimp only [C]
      nlinarith only [reserve,spending]
    have hp₀ : 1≤(1/20)*L*ρ^(1-p) := by
      have h := mul_le_mul_of_nonneg_right hPowerSpend rInv.le
      rw [cancel] at h
      linarith only [h]
    have pMoment := mul_le_mul_of_nonneg_right hp₀ (mul_nonneg hE.le powV)
    have powerPaid : ε*|v|^p≤(1/20)*R := by
      have reserve := mul_le_mul_of_nonneg_left lightPower (by norm_num : (0:ℝ)≤1/20)
      nlinarith only [pMoment,reserve]
    nlinarith only [pairUpper,quadratic,powerPaid]

private theorem light_coeff {p ρ a J : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hR : ρ≤a)
    (hJ : 0≤J)
    (hBound : (77/32)*a≤(19/20)*(27/40)*J*(13/50)) :
    p*(p-1)/2 ≤ (19/20)*(p/4)*J*(17/100:ℝ)^(p-2)/ρ := by
  have pa : 0≤p/4 := by linarith only [hp₀]
  have coef : (19/20)*(27/40)*J≤(19/20)*(p/4)*J := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hp₀]) (by norm_num)) hJ
  have total := mul_le_mul coef (total_cutoff_large hp₁) (by norm_num : (0:ℝ)≤13/50) (by positivity)
  have h := (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ)≤77/32)).trans (hBound.trans total)
  exact (coefficient_upper (by linarith only [hp₀]) hp₁).trans ((le_div_iff₀ hρ).2 h)

private theorem power_coeff {p a ratio L : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (ha : 0<a) (haU : a≤1) (hRatio : a≤ratio)
    (hL : L≤(13/40)*(1+a^(7/4:ℝ))) : L≤(13/40)*(1+ratio^(p-1)) := by
  have aE := Real.rpow_le_rpow_of_exponent_ge ha haU (show p-1≤7/4 by linarith only [hp₁])
  have bE := Real.rpow_le_rpow ha.le hRatio (show 0≤p-1 by linarith only [hp₀])
  exact hL.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (aE.trans bE)) (by norm_num))

private theorem light_power_rational {a c : ℝ} (ha : 0≤a) (hc : 0≤c)
    (h : c^4≤a^7) : c≤a^(7/4:ℝ) := by
  apply (pow_le_pow_iff_left₀ hc (Real.rpow_nonneg ha _) (by decide : (4:ℕ)≠0)).1
  rw [show (a^(7/4:ℝ))^4=a^7 by
    rw [←Real.rpow_natCast,←Real.rpow_mul ha,show (7/4:ℝ)*(4:ℕ)=(7:ℕ) by norm_num,Real.rpow_natCast]]
  exact h

theorem light_cost {p ρ δ η X G V : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hη : |η|<1)
    (hPair : PairRegion ρ ((1-|η|)/(1+|η|))) :
    let ε := 1-|η|
    let R := ρ^(1-p)*heavy (divergence p (-G)) η V
    let P := ε*paired (divergence p X) δ 0 (V/ε)
    P≤R+ε*(11/25)*ρ^p*|X|^p ∧ ((17/100)*ρ*|X|≤|G| → P≤R) := by
  have hp : 2<p := by linarith only [hp₀]
  let ε := 1-|η|
  let ratio := ε/(1+|η|)
  have hε : 0<ε := sub_pos.mpr hη
  have powerOf (L : ℝ) (hL : L≤(13/40)*(1+ratio^(p-1))) :
      L*ε^(1-p)*|V|^p≤heavy (divergence p (-G)) η V := by
    have proof := light_power_both (b:=-G) (V:=V) hp₀ hp₁ hη
    change (13/40)*(1+ratio^(p-1))*ε^(1-p)*|V|^p≤_ at proof
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hε.le _))
      (Real.rpow_nonneg (abs_nonneg V) p)).trans proof
  have quadOf (J : ℝ) (hJ : J≤1+ratio) :
      (p/4)*J*ε*|G|^(p-2)*(V/ε)^2≤heavy (divergence p (-G)) η V := by
    have proof := light_quadratic_both (b:=-G) (V:=V) hp hη
    change (p/4)*(1+ratio)*ε*|-G|^(p-2)*(V/ε)^2≤_ at proof
    rw [abs_neg] at proof
    have scale := mul_le_mul_of_nonneg_left hJ (show 0≤p/4 by linarith only [hp])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right scale hε.le) (Real.rpow_nonneg (abs_nonneg G) (p-2)))
      (sq_nonneg _)).trans proof
  rcases hPair with ⟨upper,ratioMin⟩|⟨upper,ratioMin⟩
  · have powBound := rho_power_080 hp₀ hρ upper
    have gain : (37/100:ℝ)≤(13/40)*(1+(1/3:ℝ)^(7/4:ℝ)) := by
      have h := light_power_rational (a:=1/3) (c:=9/65) (by norm_num) (by norm_num) (by norm_num)
      linarith only [h]
    refine core_light_cost (B:=177/500) (L:=37/100) (J:=4/3) hp hp₁ hρ hη
      (by norm_num) (by linarith only [powBound]) (by linarith only [powBound]) (by norm_num)
      (light_coeff hp₀ hp₁ hρ upper (by norm_num) (by norm_num)) (small_light_loss_080 hp₀ hp₁ hρ upper)
      (powerOf _ (power_coeff hp₀ hp₁ (by norm_num) (by norm_num) ratioMin gain)) (quadOf _ (by linarith only [ratioMin]))
  · have powBound := (rho_bounds hp₀ hρ upper).2
    have gain : (12/25:ℝ)≤(13/40)*(1+(2/3:ℝ)^(7/4:ℝ)) := by
      have h := light_power_rational (a:=2/3) (c:=31/65) (by norm_num) (by norm_num) (by norm_num)
      linarith only [h]
    refine core_light_cost (B:=57/125) (L:=12/25) (J:=5/3) hp hp₁ hρ hη
      (by norm_num) (by linarith only [powBound]) (by linarith only [powBound]) (by norm_num)
      (light_coeff hp₀ hp₁ hρ upper (by norm_num) (by norm_num)) (small_light_loss_100 hp₀ hp₁ hρ upper)
      (powerOf _ (power_coeff hp₀ hp₁ (by norm_num) (by norm_num) ratioMin gain)) (quadOf _ (by linarith only [ratioMin]))


end HlawkaDualTwoLightActivationBalanced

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

theorem budget_reserve {r ρ ε θ : ℝ} (hr : 1≤r) (hρ : 0<ρ) (hρM : ρ≤1/99)
    (hε : 0≤ε) (hεM : ε≤1) (hθ : 0≤θ) (hθM : θ≤1) :
    let lam := (3/25:ℝ)*ε*θ
    let a := lam*ρ^r
    let y := ρ*(1-(1+a)^(-1/r))
    (1-θ/200)*(lam*ρ^(r+1))≤1-(1+y)^(-r) := by
  let lam := (3/25:ℝ)*ε*θ
  let a := lam*ρ^r
  let y := ρ*(1-(1+a)^(-1/r))
  change (1-θ/200)*(lam*ρ^(r+1))≤1-(1+y)^(-r)
  have hrp : 0<r := by linarith
  have invr : 0≤1/r := by positivity
  have invrM : 1/r≤1 := (div_le_iff₀ hrp).2 (by linarith)
  have lam₀ : 0≤lam := by dsimp [lam]; positivity
  have lamM : lam≤(3/25)*θ := by
    dsimp [lam]
    nlinarith only [mul_nonneg hθ (sub_nonneg.mpr hεM)]
  have a₀ : 0≤a := mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _)
  have ar : a≤lam*ρ := by
    have h := Real.rpow_le_rpow_of_exponent_ge hρ (by linarith : ρ≤1) hr
    rw [Real.rpow_one] at h
    exact mul_le_mul_of_nonneg_left h lam₀
  have aM : a≤θ/800 := by
    have h := mul_le_mul lamM hρM hρ.le (by positivity : 0≤(3/25:ℝ)*θ)
    nlinarith only [ar,h,hθ]
  have y₀ : 0≤y := by
    dsimp [y]
    apply mul_nonneg hρ.le
    apply sub_nonneg.mpr
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1)
      (show (1:ℝ)≤1+a by linarith only [a₀])
      (show -(1:ℝ)/r≤0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hrp.le)
    simpa only [Real.one_rpow] using h
  have bracket := one_sub_negative_power_bracket invr a₀
  rw [show -(1/r)=-1/r by ring] at bracket
  have hRY : r*y≤ρ*a := by
    have h := mul_le_mul_of_nonneg_left bracket.2 (mul_nonneg hrp.le hρ.le)
    have e : (r*ρ)*(1/r*a)=ρ*a := by field_simp [hrp.ne'] <;> ring
    rw [e] at h
    dsimp [y]
    nlinarith only [h]
  have hRYbound : r*y≤θ/50000 := by
    have h := mul_le_mul hρM aM a₀ (by norm_num : (0:ℝ)≤1/99)
    nlinarith only [hRY,h,hθ]
  have hAfirst : (1/r)*a*(1-2*a)≤1-(1+a)^(-1/r) := by
    have hmul := mul_le_mul_of_nonneg_right (show 1/r+1≤2 by linarith only [invrM]) a₀
    have h := mul_le_mul_of_nonneg_left (show 1-2*a≤1-(1/r+1)*a by linarith only [hmul])
      (mul_nonneg invr a₀)
    exact h.trans bracket.1
  have bind : ρ*a=lam*ρ^(r+1) := by
    dsimp only [a]
    rw [Real.rpow_add hρ,Real.rpow_one]
    ring
  have hrYlower : lam*ρ^(r+1)*(1-2*a)≤r*y := by
    have h := mul_le_mul_of_nonneg_left hAfirst (mul_nonneg hrp.le hρ.le)
    have e : (r*ρ)*(1/r*a*(1-2*a))=(ρ*a)*(1-2*a) := by field_simp [hrp.ne'] <;> ring
    rw [e,bind] at h
    dsimp [y]
    nlinarith only [h]
  have bracketY := one_sub_negative_power_bracket hrp.le y₀
  have hRY₀ : 0≤r*y := mul_nonneg hrp.le y₀
  have coeff : 0≤1-2*(r*y) := by linarith only [hRYbound,hθM]
  have lowerY : r*y*(1-2*(r*y))≤1-(1+y)^(-r) := by
    have h := mul_le_mul_of_nonneg_right (show r+1≤2*r by linarith only [hr]) y₀
    exact (mul_le_mul_of_nonneg_left (by linarith only [h]) hRY₀).trans bracketY.1
  have handoff : 1-θ/200≤(1-2*a)*(1-2*(r*y)) := by
    nlinarith only [aM,hRYbound,hθ,mul_nonneg a₀ hRY₀]
  calc
    _ ≤ ((1-2*a)*(1-2*(r*y)))*(lam*ρ^(r+1)) :=
      mul_le_mul_of_nonneg_right handoff (mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _))
    _ = (lam*ρ^(r+1))*((1-2*a)*(1-2*(r*y))) := by ring
    _ = (lam*ρ^(r+1)*(1-2*a))*(1-2*(r*y)) := by ring
    _ ≤ (r*y)*(1-2*(r*y)) := mul_le_mul_of_nonneg_right hrYlower coeff
    _ ≤ _ := lowerY


end HlawkaDualTwoLightReserve

end

section

open HlawkaDualTwoLightReserve

namespace HlawkaDualTwoLightActivationBalanced

set_option autoImplicit false

theorem budget_reserve {r ρ ε θ : ℝ} (hr : 1≤r) (hρ : 0<ρ) (hρU : ρ≤1/9)
    (hPower : ρ^r≤3/125) (hε : 0≤ε) (hεU : ε≤1) (hθ : 0≤θ) (hθU : θ≤1) :
    let lam := (29/50:ℝ)*ε*θ
    let a := lam*ρ^r
    let y := ρ*(1-(1+a)^(-1/r))
    (1-(7/200)*θ)*(lam*ρ^(r+1))≤1-(1+y)^(-r) := by
  let lam := (29/50:ℝ)*ε*θ
  let a := lam*ρ^r
  let y := ρ*(1-(1+a)^(-1/r))
  change (1-(7/200)*θ)*(lam*ρ^(r+1))≤1-(1+y)^(-r)
  have hrp : 0<r := zero_lt_one.trans_le hr
  have invr : 0≤1/r := by positivity
  have invrU : 1/r≤1 := (div_le_iff₀ hrp).2 (by linarith only [hr])
  have lam₀ : 0≤lam := by dsimp [lam]; positivity
  have lamU : lam≤(29/50)*θ := by dsimp [lam]; nlinarith only [mul_nonneg (sub_nonneg.mpr hεU) hθ]
  have a₀ : 0≤a := mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _)
  have aU : a≤(29/50)*θ*(3/125) := by
    have h := mul_le_mul lamU hPower (Real.rpow_nonneg hρ.le _) (by positivity : 0≤(29/50:ℝ)*θ)
    dsimp only [a]
    nlinarith only [h]
  have y₀ : 0≤y := by
    dsimp [y]
    apply mul_nonneg hρ.le
    apply sub_nonneg.mpr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [a₀])
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hrp.le)
  have bracket := one_sub_negative_power_bracket invr a₀
  rw [show -(1/r)=-1/r by ring] at bracket
  have ryU : r*y≤ρ*a := by
    have h := mul_le_mul_of_nonneg_left bracket.2 (mul_nonneg hrp.le hρ.le)
    have eq : (r*ρ)*(1/r*a)=ρ*a := by field_simp [hrp.ne'] <;> ring
    rw [eq] at h
    dsimp [y]
    nlinarith only [h]
  have ry₀ : 0≤r*y := mul_nonneg hrp.le y₀
  have loss : 2*a+2*(r*y)≤(7/200)*θ := by
    have h := mul_le_mul hρU aU a₀ (by norm_num : (0:ℝ)≤1/9)
    nlinarith only [h,ryU,aU,hθ]
  have factor₀ : 0≤1-2*(r*y) := by linarith only [loss,a₀,hθU]
  have aLower : (1/r)*a*(1-2*a)≤1-(1+a)^(-1/r) := by
    have h := mul_le_mul_of_nonneg_right (show 1/r+1≤2 by linarith only [invrU]) a₀
    exact (mul_le_mul_of_nonneg_left (show 1-2*a≤1-(1/r+1)*a by linarith only [h])
      (mul_nonneg invr a₀)).trans bracket.1
  have bind : ρ*a=lam*ρ^(r+1) := by dsimp only [a]; rw [Real.rpow_add hρ,Real.rpow_one]; ring
  have ryLower : lam*ρ^(r+1)*(1-2*a)≤r*y := by
    have h := mul_le_mul_of_nonneg_left aLower (mul_nonneg hrp.le hρ.le)
    have eq : (r*ρ)*(1/r*a*(1-2*a))=(ρ*a)*(1-2*a) := by field_simp [hrp.ne'] <;> ring
    rw [eq,bind] at h
    dsimp [y]
    nlinarith only [h]
  have lower := (one_sub_negative_power_bracket hrp.le y₀).1
  have ryBound : r*y*(1-2*(r*y))≤1-(1+y)^(-r) := by
    have h := mul_le_mul_of_nonneg_right (show r+1≤2*r by linarith only [hr]) y₀
    exact (mul_le_mul_of_nonneg_left (by linarith only [h]) ry₀).trans lower
  have multiplier : 1-(7/200)*θ≤(1-2*a)*(1-2*(r*y)) := by
    nlinarith only [loss,mul_nonneg a₀ ry₀]
  calc
    _ ≤ ((1-2*a)*(1-2*(r*y)))*(lam*ρ^(r+1)) :=
      mul_le_mul_of_nonneg_right multiplier (mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _))
    _ = (lam*ρ^(r+1)*(1-2*a))*(1-2*(r*y)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ryLower factor₀).trans ryBound

theorem small_total_reserve {p ρ θ ε δ X G H reserve : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hρ : 0<ρ) (hρU : ρ≤1/9)
    (hθ : 0≤θ) (hθU : θ≤1) (hε : 0≤ε) (hδ : |δ|=(1-θ)*ρ)
    (hH : (p/2)*|X|^(p-2)*(G-δ*X)^2≤H)
    (hReserve : (1-(7/200)*θ)*((29/50)*ε*θ*ρ^p)≤reserve)
    (hG : |G|<(17/100)*ρ*|X|) :
    (29/50)*ε*θ*|G|^p+ε*(11/25)*ρ^p*|X|^p≤ε*H+reserve*|X|^p := by
  let U := G-δ*X
  let u := |U|/(ρ*|X|)
  let D := ρ^p*|X|^p
  let m := (29/50:ℝ)*(1-7/200-1/100)
  have hp : 2<p := by linarith only [hp₀]
  have hX : 0 < |X| := lt_of_le_of_ne (abs_nonneg _) (by
    intro hz
    have hz' : |X|=0 := hz.symm
    rw [hz',mul_zero] at hG
    exact (abs_nonneg G).not_gt hG)
  have hDen : 0<ρ*|X| := mul_pos hρ hX
  have hXp : 0≤|X|^p := Real.rpow_nonneg hX.le _
  have hD : 0≤D := mul_nonneg (Real.rpow_nonneg hρ.le _) hXp
  have hGap : 1-17/100-θ≤u := by
    have triangle := abs_add_le G (-U)
    rw [show G+ -U=δ*X by dsimp [U]; ring,abs_neg,abs_mul,hδ] at triangle
    exact (le_div_iff₀ hDen).2 (by nlinarith only [triangle,hG])
  have hU : U^2=u^2*(ρ*|X|)^2 := by
    rw [← sq_abs U]
    dsimp [u]
    field_simp [hDen.ne']
  have combineX : |X|^(p-2)*|X|^2=|X|^p := by
    rw [← Real.rpow_two,← Real.rpow_add hX,show p-2+2=p by ring]
  have combineR : ρ^(p-2)*ρ^2=ρ^p := by
    rw [← Real.rpow_two,← Real.rpow_add hρ,show p-2+2=p by ring]
  have hρB := (rho_bounds hp₀ hρ hρU).1
  have hScale : 6*ρ^p≤(p/2)*ρ^2 := by
    have h := mul_le_mul_of_nonneg_right (show 6*ρ^(p-2)≤p/2 by linarith only [hρB,hp₀]) (sq_nonneg ρ)
    nlinarith only [h,congrArg (fun z : ℝ ↦ 6*z) combineR]
  have hHeavy : 6*u^2*D≤H := by
    have h := mul_le_mul_of_nonneg_right hScale (mul_nonneg (sq_nonneg u) hXp)
    calc
      _ ≤ (p/2)*ρ^2*(u^2*|X|^p) := by dsimp [D]; nlinarith only [h]
      _ = (p/2)*|X|^(p-2)*U^2 := by rw [hU,← combineX]; ring
      _ ≤ H := hH
  have small : |G|^p≤(1/100)*D := by
    have h := Real.rpow_le_rpow (abs_nonneg G) hG.le (show 0≤p by linarith only [hp])
    rw [Real.mul_rpow (by positivity) hX.le,Real.mul_rpow (by norm_num) hρ.le] at h
    have z := mul_le_mul_of_nonneg_right (total_cutoff_small hp₀) hD
    dsimp [D] at z ⊢
    nlinarith only [h,z]
  have m₀ : 0≤m := by norm_num [m]
  have range := mul_le_mul_of_nonneg_left hGap m₀
  have reserve_bound : (11/25:ℝ)≤6*u^2+m*θ := by
    have numerical : (11/25:ℝ)≤m*(1-17/100)-m^2/24 := by norm_num [m]
    nlinarith only [range,numerical,sq_nonneg (u-m/12)]
  have pay := mul_le_mul_of_nonneg_right reserve_bound (mul_nonneg hε hD)
  have hHeavy' := mul_le_mul_of_nonneg_left hHeavy hε
  have hG' := mul_le_mul_of_nonneg_left small (show 0≤(29/50:ℝ)*ε*θ by positivity)
  have hBudget : (193/200)*((29/50)*ε*θ*ρ^p)*|X|^p≤reserve*|X|^p := by
    have coeff : (193/200:ℝ)≤1-(7/200)*θ := by linarith only [hθU]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right coeff (by positivity)).trans hReserve) hXp
  dsimp only [D,m] at pay hHeavy' hG'
  nlinarith only [pay,hHeavy',hG',hBudget]


end HlawkaDualTwoLightActivationBalanced

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualTwoLightActivation055 (heavy_bounds)
open HlawkaDualTwoLightActivation068 (heavy_power)

namespace HlawkaDualTwoLightActivationBalanced

set_option autoImplicit false

noncomputable def first_coefficient (p W s δ η : ℝ) : ℝ :=
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  s*(1+(29/50)*ε*θ*ρ^(p-1))^(-1/(p-1))

private theorem first_coefficient_bounds {p W s δ η : ℝ} (hp : 2<p) (hW : 0<W) (hs : 0<s)
    (hδ : |δ|≤s/W) (hη : |η|<1) :
    0<first_coefficient p W s δ η ∧ first_coefficient p W s δ η≤s := by
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  let A := (29/50:ℝ)*ε*θ*ρ^(p-1)
  have hρ : 0<ρ := div_pos hs hW
  have hE : 0<ε := sub_pos.mpr hη
  have hθ : 0≤θ := sub_nonneg.mpr ((div_le_iff₀ hρ).2 (by simpa using hδ))
  have hA : 0≤A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) hθ) (Real.rpow_nonneg hρ.le _)
  have hT : 0<1+A := by linarith
  have r : 0<p-1 := by linarith
  have exp : -(1:ℝ)/(p-1)≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) r.le
  change 0<s*(1+A)^(-1/(p-1)) ∧ s*(1+A)^(-1/(p-1))≤s
  exact ⟨mul_pos hs (Real.rpow_pos_of_pos hT _),
    mul_le_of_le_one_right hs.le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hA]) exp)⟩

private theorem activation_comparison {p W s δ η X G Y : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hW : 0<W) (hs : 0<s) (hm : W+s=1)
    (hρM : s/W≤1/9) (hθM : (3/5:ℝ)≤1-|δ|/(s/W)) (hδ : |δ|≤s/W) (hη : |η|<1)
    (hPair : PairRegion (s/W) ((1-|η|)/(1+|η|))) :
    let a := first_coefficient p W s δ η
    a^(1-p)*|G|^p+(1-a)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X))≤
      W^(1-p)*(|X|^p+heavy (divergence p X) δ (G-δ*X))+
      s^(1-p)*(|G|^p+heavy (divergence p (-G)) η (Y+η*G)) := by
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  let lam := (29/50:ℝ)*ε*θ
  let A := lam*ρ^(p-1)
  let a := first_coefficient p W s δ η
  let L := (1-a)/W
  let U := G-δ*X
  let V := Y+η*G
  let T := paired (divergence p X) δ η (Y+η*δ*X)
  let H := heavy (divergence p X) δ U
  let R := heavy (divergence p (-G)) η V
  let P := ε*paired (divergence p X) δ 0 (V/ε)
  have hp : 2<p := by linarith
  have hr : 0<p-1 := by linarith
  have hρ : 0<ρ := div_pos hs hW
  have hE : 0<ε := sub_pos.mpr hη
  have hE₁ : ε≤1 := by dsimp [ε]; linarith only [abs_nonneg η]
  have hθ : 0≤θ := sub_nonneg.mpr ((div_le_iff₀ hρ).2 (by simpa using hδ))
  have hθ₁ : θ≤1 := by
    dsimp [θ]
    linarith only [div_nonneg (abs_nonneg δ) hρ.le]
  have hDecomp : |δ|=(1-θ)*ρ := by dsimp [θ]; field_simp [hρ.ne'] <;> ring
  have hA : 0≤A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) hθ) (Real.rpow_nonneg hρ.le _)
  have Aa : a=s*(1+A)^(-1/(p-1)) := rfl
  obtain ⟨ha,haU⟩ := first_coefficient_bounds hp hW hs hδ hη
  have hsA : 0<1-a := by linarith only [hm,hW,haU]
  have hL₁ : 1≤L := (le_div_iff₀ hW).2 (by linarith only [hm,haU])
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have Lform : L=1+ρ*(1-(1+A)^(-1/(p-1))) := by
    dsimp only [L,ρ]
    rw [Aa]
    field_simp [hW.ne']
    nlinarith only [hm]
  have hδ₁ : |δ|<1 := hδ.trans_lt (hρM.trans_lt (by norm_num))
  have hHeavy := heavy_bounds (b:=X) (δ:=δ) (u:=U) hp hδ₁
  have hPower := heavy_power (b:=X) (δ:=δ) (u:=U) hp₀ hp₁ hδ₁
  have hLight := light_cost (δ := δ) (η := η) (X := X) (G := G) (V := V) hp₀ hp₁ hρ hη hPair
  have hRes : (1-(7/200)*θ)*(lam*ρ^p)≤1-L^(1-p) := by
    have h := budget_reserve (r := p-1) (by linarith) hρ hρM (rho_bounds hp₀ hρ hρM).2
      hE.le hE₁ hθ hθ₁
    change (1-(7/200)*θ)*(lam*ρ^(p-1+1))≤1-(1+ρ*(1-(1+A)^(-1/(p-1))))^(-(p-1)) at h
    rw [show p-1+1=p by ring,show -(p-1)=1-p by ring,← Lform] at h
    exact h
  have paid : lam*|G|^p+P≤ε*H+ρ^(1-p)*R+(1-L^(1-p))*|X|^p := by
    by_cases hG : (17/100)*ρ*|X|≤|G|
    · have heavyCost := heavy_comparison hp₀ hp₁ hρ hρM hθ hθ₁ hθM hDecomp hHeavy.1 hPower
      rw [show δ*X+U=G by dsimp [U]; ring] at heavyCost
      have cost := mul_le_mul_of_nonneg_left heavyCost hE.le
      have reserve := mul_le_mul_of_nonneg_right hRes (Real.rpow_nonneg (abs_nonneg X) p)
      have light := hLight.2 hG
      change P≤ρ^(1-p)*R at light
      dsimp only [lam] at reserve ⊢
      nlinarith only [cost,reserve,light]
    · have heavyCost := small_total_reserve hp₀ hρ hρM hθ hθ₁ hE.le hDecomp hHeavy.1 hRes
        (lt_of_not_ge hG)
      have light := hLight.1
      change P≤ρ^(1-p)*R+ε*(11/25)*ρ^p*|X|^p at light
      dsimp only [lam]
      nlinarith only [heavyCost,light]
  have hPR := paired_perturb (δ := δ) (η := η) (u := U) (v := V)
    (divergence_convex (g := X) hp) hδ₁ hη
  rw [show V-η*U=Y+η*δ*X by dsimp [V,U]; ring] at hPR
  change T≤ |η| * H+P at hPR
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ₁
  have hT : 0≤T := heavy_nonneg hp hPair
  have c : L^(1-p)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by linarith)
  have hScaled := mul_le_of_le_one_left hT c
  have hEH : ε*H+|η| * H=H := by dsimp [ε]; ring
  have normalized : lam*|G|^p+L^(1-p)*(|X|^p+T)≤|X|^p+H+ρ^(1-p)*R := by
    nlinarith only [hPR,hScaled,paid,hEH]
  have coefL : W^(1-p)*L^(1-p)=(1-a)^(1-p) := by
    rw [← Real.mul_rpow hW.le hL.le,show W*L=1-a by dsimp [L]; field_simp [hW.ne']]
  have coefR : W^(1-p)*ρ^(1-p)=s^(1-p) := by
    rw [← Real.mul_rpow hW.le hρ.le,show W*ρ=s by dsimp [ρ]; field_simp [hW.ne']]
  have coefA : a^(1-p)=s^(1-p)+lam*W^(1-p) := by
    have aBase : 0<1+A := by linarith
    rw [Aa,Real.mul_rpow hs.le (Real.rpow_nonneg aBase.le _),← Real.rpow_mul aBase.le,
      show (-1/(p-1))*(1-p)=1 by field_simp [hr.ne'] <;> ring,Real.rpow_one]
    have aρ : s^(1-p)*ρ^(p-1)=W^(1-p) := by
      dsimp [ρ]
      rw [Real.div_rpow hs.le hW.le,show 1-p=-(p-1) by ring,Real.rpow_neg hs.le,Real.rpow_neg hW.le]
      field_simp [(Real.rpow_pos_of_pos hs (p-1)).ne',(Real.rpow_pos_of_pos hW (p-1)).ne']
    have hAρ := congrArg (fun x : ℝ ↦ lam*x) aρ
    dsimp only [A]
    nlinarith only [hAρ]
  have h := mul_le_mul_of_nonneg_left normalized (Real.rpow_nonneg hW.le (1-p))
  change a^(1-p)*|G|^p+(1-a)^(1-p)*(|X|^p+T)≤W^(1-p)*(|X|^p+H)+s^(1-p)*(|G|^p+R)
  rw [coefA,← coefL,← coefR]
  nlinarith only [h]

def Eligible (a b : ℝ) : Prop :=
  (a+b≤2/25 ∧ (1/50:ℝ)≤a ∧ (1/50:ℝ)≤b) ∨
    (a+b≤1/10 ∧ (1/25:ℝ)≤a ∧ (1/25:ℝ)≤b)

private theorem ratio_of_pair {u v r : ℝ} (hu : 0<u) (hv : 0<v)
    (h₁ : r*u≤v) (h₂ : r*v≤u) :
    let η := (u-v)/(u+v)
    r≤(1-|η|)/(1+|η|) := by
  let s := u+v
  let η := (u-v)/s
  have hs : 0<s := add_pos hu hv
  have plus : 1+η=2*u/s := by dsimp [η,s]; field_simp [show u+v≠0 by positivity] <;> ring
  have minus : 1-η=2*v/s := by dsimp [η,s]; field_simp [show u+v≠0 by positivity] <;> ring
  change r≤(1-|η|)/(1+|η|)
  rcases le_or_gt 0 η with t|t
  · rw [abs_of_nonneg t,plus,minus]
    have form : (2*v/s)/(2*u/s)=v/u := by field_simp [hs.ne',hu.ne']
    rw [form]
    exact (le_div_iff₀ hu).2 h₁
  · rw [abs_of_neg t,show 1-(-η)=1+η by ring,show 1+(-η)=1-η by ring,plus,minus]
    have form : (2*u/s)/(2*v/s)=u/v := by field_simp [hs.ne',hv.ne']
    rw [form]
    exact (le_div_iff₀ hv).2 h₂

theorem cap_one_moment_budget {p w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hHeavy₀ : w₀≤47/100) (hHeavy₁ : w₁≤47/100) (hWsum : w₀+w₁+w₂+w₃=1)
    (hPair : Eligible w₂ w₃) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1 ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  let s := w₂+w₃
  let W := w₀+w₁
  let δ := (w₀-w₁)/W
  let η := (w₂-w₃)/s
  let a₁ := first_coefficient p W s δ η
  let a₂ := (1-a₁)*((1-η*δ)/2)
  let a₃ := (1-a₁)*((1+η*δ)/2)
  have hp : 2<p := by linarith
  have hs : 0<s := add_pos hw₂ hw₃
  have hW : 0<W := add_pos hw₀ hw₁
  have hsum : W+s=1 := by dsimp [W,s]; linarith only [hWsum]
  have hS : s≤1/10 := by
    rcases hPair with ⟨v,_,_⟩|⟨v,_,_⟩
    · change s≤2/25 at v
      linarith only [v]
    · exact v
  have hρ : s/W≤1/9 := (div_le_iff₀ hW).2 (by linarith only [hS,hsum])
  have hδStrong : |δ|≤(2/5)*(s/W) := by
    dsimp [δ]
    rw [abs_div,abs_of_pos hW,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hW.le
    rw [abs_le]
    dsimp [s] at hS ⊢
    exact ⟨by linarith only [hHeavy₁,hWsum,hS],by linarith only [hHeavy₀,hWsum,hS]⟩
  have hδ : |δ|≤s/W := hδStrong.trans (mul_le_of_le_one_left (div_nonneg hs.le hW.le) (by norm_num))
  have hθ : (3/5:ℝ)≤1-|δ|/(s/W) := by
    have h := (div_le_iff₀ (div_pos hs hW)).2 hδStrong
    linarith only [h]
  have region : PairRegion (s/W) ((1-|η|)/(1+|η|)) := by
    rcases hPair with ⟨v,h2,h3⟩|⟨v,h2,h3⟩
    · change s≤2/25 at v
      refine Or.inl ⟨(div_le_iff₀ hW).2 (by linarith only [v,hsum]),?_⟩
      exact ratio_of_pair hw₂ hw₃ (by dsimp [s] at v; linarith only [v,h3])
        (by dsimp [s] at v; linarith only [v,h2])
    · refine Or.inr ⟨hρ,?_⟩
      exact ratio_of_pair hw₂ hw₃ (by linarith only [v,h3]) (by linarith only [v,h2])
  have hδ₁ : |δ|<1 := hδ.trans_lt (hρ.trans_lt (by norm_num))
  have hη : |η|<1 := by
    dsimp [η]
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,one_mul,abs_lt]
    dsimp [s]
    exact ⟨by linarith only [hw₂],by linarith only [hw₃]⟩
  obtain ⟨ha₁,ha₁U⟩ := first_coefficient_bounds hp hW hs hδ hη
  have hA : 0<1-a₁ := by linarith only [ha₁U,hsum,hW]
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ₁
  have hA₂ : 0<a₂ := mul_pos hA (by
    have h := (abs_lt.mp hPair).1
    exact div_pos (show 0<1-η*δ by nlinarith only [h]) (by norm_num))
  have hA₃ : 0<a₃ := mul_pos hA (by
    have h := (abs_lt.mp hPair).2
    exact div_pos (show 0<1+η*δ by nlinarith only [h]) (by norm_num))
  have hSumA : a₁+a₂+a₃=1 := by dsimp only [a₂,a₃]; ring
  refine ⟨a₁,a₂,a₃,ha₁,hA₂,hA₃,hSumA,?_⟩
  intro f₀ f₁ f₂ f₃ hSum
  let X := f₀-f₁
  let G := f₀+f₁
  let Y := f₂-f₃
  have rows₀ := power_pair_identity (g := X) (d := G) (p := p) hW hδ₁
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
  have pairs := power_pair_identity (g := X) (d := Y) (p := p) hA hPair
  have pairEq : a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p=
      (1-a₁)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X)) := by
    rw [show (X+Y)/2=f₀+f₂ by dsimp [X,Y]; linarith only [hSum],
      show (X-Y)/2=f₀+f₃ by dsimp [X,Y]; linarith only [hSum],
      show Y-(-η*δ)*X=Y+η*δ*X by ring] at pairs
    simpa only [a₂,a₃,paired,neg_mul,← sub_eq_add_neg,sub_neg_eq_add] using pairs
  have h := activation_comparison (δ := δ) (η := η) (X := X) (G := G) (Y := Y)
    hp₀ hp₁ hW hs hsum hρ hθ hδ hη region
  change a₁^(1-p)*|G|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤_
  nlinarith only [h,rows₀,rows₁,pairEq]


end HlawkaDualTwoLightActivationBalanced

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

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaDualTwoLightActivationBalanced HlawkaDualTwoLightScalar

namespace HlawkaDualTwoLightActivationBalanced

set_option autoImplicit false

theorem two_light_any_pair {p : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHead : ∀ i,w i≤47/100)
    (hTail : Eligible (w 2) (w 3) ∨ Eligible (w 1) (w 3) ∨ Eligible (w 2) (w 1)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp : 1<p := by linarith only [hp₀]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp])).2 (by ring_nf; linarith only)
  have hK := one_le_cyclicConstant hp
  have hJ := HlawkaDualInterpolation.light_cap_lower hq hK (hw 0).le ((hHead 0).trans (by norm_num))
  have hInv : 1/cyclicConstant p≤1 := by
    exact (div_le_iff₀ (zero_lt_one.trans_le hK)).2 (by simpa only [one_mul] using hK)
  have nonneg := mul_nonneg (zero_le_one.trans hq)
    (mul_nonneg (show 0≤1-2*w 0 by linarith only [hHead 0]) (sub_nonneg.mpr hInv))
  have hCap : 1≤w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1)) :=
    (by linarith only [nonneg] : 1≤1+p/(p-1)*((1-2*w 0)*(1-1/cyclicConstant p))).trans hJ
  have hsum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using hMass
  apply scalar_budget_of_four hp w hw
  rcases hTail with h | h | h
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 1) (hw 2) (hw 3)
      (hHead 0) (hHead 1) hsum h
    exact ⟨a,b,c,ha,hb,hc,hA.le.trans hCap,hF⟩
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 2) (hw 1) (hw 3)
      (hHead 0) (hHead 2) (by linarith only [hsum]) h
    refine ⟨b,a,c,hb,ha,hc,by linarith only [hA,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₂ f₁ f₃ (by linarith only [hf])
    linarith only [h]
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 3) (hw 2) (hw 1)
      (hHead 0) (hHead 3) (by linarith only [hsum]) h
    refine ⟨c,b,a,hc,hb,ha,by linarith only [hA,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₃ f₂ f₁ (by linarith only [hf])
    linarith only [h]

theorem two_light_any_pair_from_threshold {p : ℝ} (hp₀ : Real.log 3/Real.log (3/2)≤p) (hp₁ : p≤11/4)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHead : w 0≤47/100)
    (hLight : ∀ i,i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0)
    (hTail : Eligible (w 2) (w 3) ∨ Eligible (w 1) (w 3) ∨ Eligible (w 2) (w 1)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp₂ := HlawkaDualTwoLightActivationScalar.activation_lower.trans hp₀
  have hp : 1<p := by linarith only [hp₂]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp])).2 (by ring_nf; linarith only)
  have hK := one_le_cyclicConstant hp
  have hFactor := Real.rpow_le_one_of_one_le_of_nonpos
    (show 1≤2*cyclicConstant p-1 by linarith only [hK]) (show 1-p/(p-1)≤0 by linarith only [hq])
  refine two_light_any_pair hp₂ hp₁ w hw hMass (fun i ↦ ?_) hTail
  by_cases h : i=0
  · simpa only [h] using hHead
  exact (hLight i h).trans ((mul_le_of_le_one_left (hw 0).le hFactor).trans hHead)


end HlawkaDualTwoLightActivationBalanced

end

section

namespace HlawkaDualTwoLightActivation068

set_option autoImplicit false

private theorem upper_rpow (m n : ℕ) (hn : 0<n) {x y e : ℝ}
    (hx : 0≤x) (hy : 0≤y) (he : e*(n:ℝ)=(m:ℝ)) (h : x^m≤y^n) : x^e≤y := by
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hy (show 0<(n:ℝ) by exact_mod_cast hn)).1
  rw [← Real.rpow_mul hx,he,Real.rpow_natCast,Real.rpow_natCast]
  exact h

theorem rho_bounds {p ρ : ℝ} (hp : (27/10:ℝ)≤p) (hρ : 0<ρ) (hρU : ρ≤17/233) :
    ρ^(p-2)≤161/1000 ∧ ρ^(p-1)≤3/250 := by
  have one := hρU.trans (by norm_num : (17/233:ℝ)≤1)
  have first : (17/233:ℝ)^(7/10:ℝ)≤161/1000 :=
    upper_rpow 7 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have second : (17/233:ℝ)^(17/10:ℝ)≤3/250 :=
    upper_rpow 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨(Real.rpow_le_rpow_of_exponent_ge hρ one (show 7/10≤p-2 by linarith only [hp])).trans
      ((Real.rpow_le_rpow hρ.le hρU (by norm_num : (0:ℝ)≤7/10)).trans first),
    (Real.rpow_le_rpow_of_exponent_ge hρ one (show 17/10≤p-1 by linarith only [hp])).trans
      ((Real.rpow_le_rpow hρ.le hρU (by norm_num : (0:ℝ)≤17/10)).trans second)⟩

theorem total_cutoff_small {p : ℝ} (hp : (27/10:ℝ)≤p) : (9/50:ℝ)^p≤1/100 := by
  have base : (9/50:ℝ)^(27/10:ℝ)≤1/100 :=
    upper_rpow 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp).trans base

theorem total_cutoff_large {p : ℝ} (hp : p≤11/4) : (11/40:ℝ)≤(9/50:ℝ)^(p-2) := by
  have base : (11/40:ℝ)≤(9/50:ℝ)^(3/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ)≤11/40) (Real.rpow_nonneg (by norm_num) _)
      (by decide : (4:ℕ)≠0)).1
    rw [show ((9/50:ℝ)^(3/4:ℝ))^4=(9/50:ℝ)^3 by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (3/4:ℝ)*(4:ℕ)=(3:ℕ) by norm_num,
        Real.rpow_natCast]]
    norm_num
  exact base.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show p-2≤3/4 by linarith only [hp]))

private theorem loss_endpoint :
    (21/32:ℝ)*((7/4)/(313/1000))^(8/3:ℝ)*(17/233:ℝ)^(23/12:ℝ)≤11/25 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (12:ℕ)≠0)).1
  rw [mul_pow,mul_pow,show (((7/4:ℝ)/(313/1000))^(8/3:ℝ))^12=((7/4:ℝ)/(313/1000))^32 by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (8/3:ℝ)*(12:ℕ)=(32:ℕ) by norm_num,
      Real.rpow_natCast],
    show (((17/233:ℝ)^(23/12:ℝ))^12)=(17/233:ℝ)^23 by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (23/12:ℝ)*(12:ℕ)=(23:ℕ) by norm_num,
        Real.rpow_natCast]]
  norm_num

private theorem normalized_loss {p ρ : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hρ : 0<ρ) (hρU : ρ≤17/233) :
    let e := (2:ℝ)/(p-2)
    ((p-1)*(p-2)/2)*((p-1)/(313/1000))^e*ρ^(2-p+e)≤11/25 := by
  let e := (2:ℝ)/(p-2)
  let R := (17/233:ℝ)
  let B := (313/1000:ℝ)
  let a := (p-1)/B
  let aMax := (7/4)/B
  let c := (p-1)*(p-2)/2
  change c*a^e*ρ^(2-p+e)≤11/25
  have hP : 2<p := by linarith only [hp₀]
  have r0 : 0<R := by norm_num [R]
  have r1 : R≤1 := by norm_num [R]
  have b0 : 0<B := by norm_num [B]
  have a0 : 0<a := div_pos (by linarith only [hP]) b0
  have aM : a≤aMax := div_le_div_of_nonneg_right (by linarith only [hp₁]) b0.le
  have e0 : (8/3:ℝ)≤e := by
    apply (le_div_iff₀ (show 0<p-2 by linarith only [hP])).2
    linarith only [hp₁]
  have exp : 0≤2-p+e := by linarith only [hp₁,e0]
  have c0 : 0≤c := div_nonneg (mul_nonneg (by linarith only [hP]) (by linarith only [hP])) (by norm_num)
  have cBound : c≤21/32 := by
    have this := mul_le_mul (show p-1≤7/4 by linarith only [hp₁])
      (show p-2≤3/4 by linarith only [hp₁]) (show 0≤p-2 by linarith only [hP]) (by norm_num)
    dsimp [c]
    linarith only [this]
  have repr : a^e*R^(2-p+e)=R^(2-p)*(R*a)^e := by
    rw [Real.mul_rpow r0.le a0.le,Real.rpow_add r0]
    ring
  have repMax : R^(-3/4:ℝ)*(R*aMax)^(8/3:ℝ)=aMax^(8/3:ℝ)*R^(23/12:ℝ) := by
    rw [Real.mul_rpow r0.le (a0.le.trans aM),←mul_assoc,←Real.rpow_add r0]
    norm_num <;> ring
  have bndR := Real.rpow_le_rpow_of_exponent_ge r0 r1 (show (-3/4:ℝ)≤2-p by linarith only [hp₁])
  have ratioBound : (R*a)^e≤(R*aMax)^(8/3:ℝ) := by
    refine (Real.rpow_le_rpow (mul_nonneg r0.le a0.le) (mul_le_mul_of_nonneg_left aM r0.le)
      (by linarith only [e0])).trans ?_
    exact Real.rpow_le_rpow_of_exponent_ge (mul_pos r0 (a0.trans_le aM)) (by norm_num [R,aMax,B]) e0
  calc
    _ ≤ c*(a^e*R^(2-p+e)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hρU exp)
        (mul_nonneg c0 (Real.rpow_nonneg a0.le _))
    _ = c*(R^(2-p)*(R*a)^e) := by rw [repr]
    _ ≤ (21/32)*(R^(-3/4:ℝ)*(R*aMax)^(8/3:ℝ)) := mul_le_mul cBound
      (mul_le_mul bndR ratioBound (Real.rpow_nonneg (mul_nonneg r0.le a0.le) _)
        (Real.rpow_nonneg r0.le _))
      (mul_nonneg (Real.rpow_nonneg r0.le _) (Real.rpow_nonneg (mul_nonneg r0.le a0.le) _)) (by norm_num)
    _ = (21/32)*aMax^(8/3:ℝ)*R^(23/12:ℝ) := by rw [repMax]; ring
    _ ≤ _ := loss_endpoint

theorem small_light_loss {p ρ : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hρU : ρ≤17/233) :
    let C := p*(p-1)/2
    (1-2/p)*C*(2*C/(p*((313/1000)*ρ^(1-p))))^(2/(p-2))≤(11/25)*ρ^p := by
  dsimp only
  let e := (2:ℝ)/(p-2)
  let C := p*(p-1)/2
  let B := (313/1000:ℝ)
  change (1-2/p)*C*(2*C/(p*(B*ρ^(1-p))))^e≤(11/25)*ρ^p
  have hp : 2<p := by linarith only [hp₀]
  have p0 : 0<p := by linarith only [hp]
  have B0 : 0<B := by norm_num [B]
  have coeff : (1-2/p)*C=(p-1)*(p-2)/2 := by dsimp [C]; field_simp [p0.ne'] <;> ring
  have quotient : 2*C/(p*(B*ρ^(1-p)))=((p-1)/B)*ρ^(p-1) := by
    rw [show 1-p=-(p-1) by ring,Real.rpow_neg hρ.le]
    dsimp only [C]
    field_simp [p0.ne',B0.ne',(Real.rpow_pos_of_pos hρ (p-1)).ne'] <;> ring
  have exp : (p-1)*e=(2-p+e)+p := by
    dsimp [e]
    field_simp [show p-2≠0 by linarith only [hp]]
    ring
  rw [coeff,quotient,Real.mul_rpow (div_nonneg (by linarith only [hp]) B0.le) (Real.rpow_nonneg hρ.le _),
    ← Real.rpow_mul hρ.le,exp,Real.rpow_add hρ,← mul_assoc]
  simpa only [mul_assoc,e,B] using
    mul_le_mul_of_nonneg_right (normalized_loss hp₀ hp₁ hρ hρU) (Real.rpow_nonneg hρ.le p)


end HlawkaDualTwoLightActivation068

end

section

open HlawkaDualTwoLightPower HlawkaTwoPlusTwo

namespace HlawkaDualTwoLightActivation068

set_option autoImplicit false

private theorem shape {p θ : ℝ} (hp : (27/10:ℝ)≤p) (hθ : 0≤θ) (hT : θ≤1) :
    θ*(1-θ)^(p-2)≤(1/3:ℝ) := by
  let u := 1-θ
  have hu : 0≤u := sub_nonneg.mpr hT
  have hu1 : u≤1 := by dsimp [u]; linarith only [hθ]
  have relax := Real.rpow_le_rpow_of_exponent_ge' hu hu1 (by norm_num : (0:ℝ)≤2/3)
    (show (2/3:ℝ)≤p-2 by linarith only [hp])
  refine (mul_le_mul_of_nonneg_left relax hθ).trans ?_
  apply (pow_le_pow_iff_left₀ (mul_nonneg hθ (Real.rpow_nonneg hu _)) (by norm_num)
    (by decide : (3:ℕ)≠0)).1
  have power : (u^(2/3:ℝ))^3=u^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hu,show (2/3:ℝ)*(3:ℕ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  rw [mul_pow,power]
  have cube : θ^3≤θ^2 := by nlinarith only [mul_nonneg (sq_nonneg θ) hu]
  have sq : θ^2≤θ := by nlinarith only [mul_nonneg hθ hu]
  have fact : 108/3125-θ^3*u^2=(5*θ-3)^2*(100*θ^2+40*θ+12-125*θ^3)/3125 := by
    dsimp [u]
    ring
  have nonneg : 0≤100*θ^2+40*θ+12-125*θ^3 := by linarith only [cube,sq,hθ]
  have r := div_nonneg (mul_nonneg (sq_nonneg (5*θ-3)) nonneg) (by norm_num : (0:ℝ)≤3125)
  rw [←fact] at r
  linarith only [r]

private theorem delta_power {ρ θ δ r : ℝ} (hr : 2≤r) (hρ : 0<ρ) (hθ : 0≤θ) (hT : θ≤1)
    (hδ : |δ|=(1-θ)*ρ) : |δ|^r≤(1-θ)^2*ρ^r := by
  have u := sub_nonneg.mpr hT
  have h := Real.rpow_le_rpow_of_exponent_ge' u (by linarith only [hθ] : 1-θ≤1)
    (by norm_num : (0:ℝ)≤2) hr
  rw [Real.rpow_two] at h
  rw [hδ,Real.mul_rpow u hρ.le]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hρ.le _)

private theorem complete_linear {p X U δ ell : ℝ} (hp : 2<p) :
    ell*p*|δ|^(p-1)*|X|^(p-1)*|U| ≤
      (11/125)*|X|^(p-2)*U^2+((ell*p)^2/(4*(11/125)))*|δ|^(2*p-2)*|X|^p := by
  let a := |X|^((p-2)/2)*|U|
  let b := ell*p*|δ|^(p-1)*|X|^(p/2)
  have power : |X|^((p-2)/2)*|X|^(p/2)=|X|^(p-1) := by
    rw [←Real.rpow_add_of_nonneg (abs_nonneg X) (by linarith only [hp]) (by linarith only [hp]),
      show (p-2)/2+p/2=p-1 by ring]
  have prod : a*b=ell*p*|δ|^(p-1)*|X|^(p-1)*|U| := by rw [←power]; dsimp [a,b]; ring
  have aSq : a^2=|X|^(p-2)*U^2 := by
    dsimp [a]
    rw [mul_pow,sq_abs,←Real.rpow_two,←Real.rpow_mul (abs_nonneg X),show (p-2)/2*2=p-2 by ring]
  have dSq : (|δ|^(p-1))^2=|δ|^(2*p-2) := by
    rw [←Real.rpow_two,←Real.rpow_mul (abs_nonneg δ),show (p-1)*2=2*p-2 by ring]
  have xSq : (|X|^(p/2))^2=|X|^p := by
    rw [←Real.rpow_two,←Real.rpow_mul (abs_nonneg X),show p/2*2=p by ring]
  have bSq : b^2=(ell*p)^2*|δ|^(2*p-2)*|X|^p := by dsimp [b]; rw [mul_pow,mul_pow,dSq,xSq]
  calc
    _ = a*b := prod.symm
    _ ≤ a*b+(11/125)*(a-b/(2*(11/125)))^2 :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = (11/125)*a^2+b^2/(4*(11/125)) := by ring
    _ = _ := by rw [aSq,bSq]; ring

theorem heavy_comparison {p X U δ ρ θ H : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hρU : ρ≤17/233)
    (hθ : 0≤θ) (hT : θ≤1) (hδ : |δ|=(1-θ)*ρ)
    (hQuad : (p/2)*|X|^(p-2)*U^2≤H) (hPower : (13/20)*|U|^p≤H) :
    (57/100)*θ*|δ*X+U|^p≤H+(1-θ/50)*((57/100)*θ*ρ^p)*|X|^p := by
  let ell := (57/100:ℝ)*θ
  let C := p*(p-1)/2
  let E := (11/125:ℝ)
  let L := (57/100:ℝ)*p^2*ρ^(p-2)/(4*E)
  let u := 1-θ
  change ell*|δ*X+U|^p≤H+(1-θ/50)*(ell*ρ^p)*|X|^p
  have hp : 2<p := by linarith only [hp₀]
  have pp : 0<p := by linarith only [hp]
  have ell0 : 0≤ell := by dsimp [ell]; positivity
  have ellU : ell≤57/100 := by dsimp [ell]; linarith only [hT]
  have hC := HlawkaDualTwoLightActivation055.coefficient_upper hp hp₁
  have C0 : 0≤C := div_nonneg (mul_nonneg pp.le (by linarith only [hp])) (by norm_num)
  have er0 := Real.rpow_nonneg hρ.le (p-2)
  have θshape := shape hp₀ hθ hT
  have u0 : 0≤u := sub_nonneg.mpr hT
  have rhoE := (rho_bounds hp₀ hρ hρU).1
  have facBound : ell*C*|δ|^(p-2)+E≤(3/25)*(p/2) := by
    rw [hδ,Real.mul_rpow u0 hρ.le]
    have bulk := mul_le_mul hC rhoE er0 (by norm_num : (0:ℝ)≤77/32)
    have f := mul_le_mul θshape bulk (mul_nonneg C0 er0) (by norm_num : (0:ℝ)≤1/3)
    calc
      _ = (57/100)*(θ*(1-θ)^(p-2)*(p*(p-1)/2*ρ^(p-2)))+E := by dsimp [ell,C,u]; ring
      _ ≤ (57/100)*(1/3*(77/32*(161/1000)))+E :=
        add_le_add (mul_le_mul_of_nonneg_left f (by norm_num)) (le_refl E)
      _ ≤ (3/25)*(27/20) := by norm_num [E]
      _ ≤ _ := by linarith only [hp₀]
  have eX := Real.rpow_nonneg (abs_nonneg X) (p-2)
  have pU := Real.rpow_nonneg (abs_nonneg U) p
  have upper := HlawkaDualPairQuadratic.remainder_upper (b:=δ*X) (h:=U) hp (by linarith only [hp₁])
  rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at upper
  have hSpendQ := mul_le_mul_of_nonneg_left hQuad (by norm_num : (0:ℝ)≤3/25)
  have hSpendP := mul_le_mul_of_nonneg_left hPower (by norm_num : (0:ℝ)≤22/25)
  have scalar := mul_le_mul_of_nonneg_right facBound (mul_nonneg eX (sq_nonneg U))
  have powerSpend := mul_le_mul_of_nonneg_right (show ell≤(22/25)*(13/20) by linarith only [ellU]) pU
  have paid : ell*divergence p (δ*X) U+E*|X|^(p-2)*U^2≤H := by
    change divergence p (δ*X) U≤C*(|δ|^(p-2)*|X|^(p-2))*U^2+|U|^p at upper
    calc
      _ ≤ ell*(C*(|δ|^(p-2)*|X|^(p-2))*U^2+|U|^p)+E*|X|^(p-2)*U^2 :=
        add_le_add (mul_le_mul_of_nonneg_left upper ell0) (le_refl _)
      _ = (ell*C*|δ|^(p-2)+E)*(|X|^(p-2)*U^2)+ell*|U|^p := by ring
      _ ≤ (3/25)*(p/2)*(|X|^(p-2)*U^2)+(22/25)*(13/20)*|U|^p := add_le_add scalar powerSpend
      _ ≤ _ := by nlinarith only [hSpendQ,hSpendP]
  have signedAbs : |signedPower (p-1) (δ*X)|=|δ|^(p-1)*|X|^(p-1) := by
    have exponent : 1<p-1 := by linarith only [hp]
    rw [HlawkaDualTwoLightActivation055.signedPower_factor exponent,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (δ*X)) _),mul_comm |δ*X|,
      ← Real.rpow_add_one' (abs_nonneg (δ*X)) (by linarith only [hp] : p-1-1+1≠0),
      show p-1-1+1=p-1 by ring,abs_mul,Real.mul_rpow (abs_nonneg δ) (abs_nonneg X)]
  have linear := le_abs_self (signedPower (p-1) (δ*X)*U)
  rw [abs_mul (signedPower (p-1) (δ*X)),signedAbs] at linear
  have scaled := mul_le_mul_of_nonneg_left linear (mul_nonneg ell0 pp.le)
  have completed := complete_linear (X:=X) (U:=U) (δ:=δ) (ell:=ell) hp
  have dp := delta_power hp.le hρ hθ hT hδ
  have dc := delta_power (show 2≤2*p-2 by linarith only [hp]) hρ hθ hT hδ
  have e : ρ^(2*p-2)=ρ^p*ρ^(p-2) := by rw [←Real.rpow_add hρ,show p+(p-2)=2*p-2 by ring]
  rw [e] at dc
  have pSq : p^2≤(11/4:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) (show 0≤p+11/4 by positivity)]
  have Lbound : L≤99/50 := by
    have h := mul_le_mul pSq rhoE er0 (sq_nonneg (11/4:ℝ))
    calc
      _ = ((57/100)/(4*E))*(p^2*ρ^(p-2)) := by dsimp [L]; ring
      _ ≤ ((57/100)/(4*E))*((11/4:ℝ)^2*(161/1000)) :=
        mul_le_mul_of_nonneg_left h (by norm_num [E])
      _ ≤ _ := by norm_num [E]
  have shapeLoss : u^2*(1+L*θ)≤1-θ/50 := by
    have order := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right Lbound hθ) 1) (sq_nonneg u)
    have poly : 1-θ/50-u^2*(1+(99/50)*θ)=θ^2*((148/50)-(99/50)*θ) := by dsimp [u]; ring
    have h := mul_nonneg (sq_nonneg θ) (show 0≤(148/50)-(99/50:ℝ)*θ by linarith only [hT])
    rw [←poly] at h
    linarith only [h,order]
  have capCross : ((ell*p)^2/(4*E))*|δ|^(2*p-2)≤u^2*(L*θ)*(ell*ρ^p) := by
    calc
      _ ≤ ((ell*p)^2/(4*E))*(u^2*(ρ^p*ρ^(p-2))) :=
        mul_le_mul_of_nonneg_left dc (by dsimp [E]; positivity)
      _ = _ := by dsimp [ell,L]; ring
  have total : ell*|δ|^p+((ell*p)^2/(4*E))*|δ|^(2*p-2)≤(1-θ/50)*(ell*ρ^p) := by
    have left := mul_le_mul_of_nonneg_left dp ell0
    have right := mul_le_mul_of_nonneg_right shapeLoss (mul_nonneg ell0 (Real.rpow_nonneg hρ.le p))
    nlinarith only [left,capCross,right]
  have bind : ell*|δ*X+U|^p=ell*divergence p (δ*X) U+
      ell*p*signedPower (p-1) (δ*X)*U+ell*|δ|^p*|X|^p := by
    unfold divergence
    rw [abs_mul,Real.mul_rpow (abs_nonneg δ) (abs_nonneg X)]
    ring
  have rem := mul_le_mul_of_nonneg_right total (Real.rpow_nonneg (abs_nonneg X) p)
  dsimp only [E] at paid completed rem
  nlinarith only [bind,scaled,completed,paid,rem]


end HlawkaDualTwoLightActivation068

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualTwoLightPositiveCap
open HlawkaDualTwoLightActivation055 (paired_upper light_quadratic coefficient_upper)

namespace HlawkaDualTwoLightActivation068

set_option autoImplicit false

theorem light_cost {p ρ δ η X G V : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hρU : ρ≤17/233) (hη : |η|<1) :
    let ε := 1-|η|
    let R := ρ^(1-p)*heavy (divergence p (-G)) η V
    let P := ε*paired (divergence p X) δ 0 (V/ε)
    P ≤ R+ε*(11/25)*ρ^p*|X|^p ∧ ((9/50)*ρ*|X| ≤ |G| → P ≤ R) := by
  let ε := 1-|η|
  let v := V/ε
  let R := ρ^(1-p)*heavy (divergence p (-G)) η V
  let P := ε*paired (divergence p X) δ 0 v
  let C := p*(p-1)/2
  let B := (313/1000:ℝ)
  change P≤R+ε*(11/25)*ρ^p*|X|^p ∧ ((9/50)*ρ*|X|≤|G| → P≤R)
  have hp : 2<p := by linarith only [hp₀]
  have C₀ : 0<C := div_pos (mul_pos (by linarith only [hp]) (by linarith only [hp])) (by norm_num)
  have hE : 0<ε := sub_pos.mpr hη
  have e₀ : 0≤p-2 := by linarith only [hp]
  have ρinv : 0<ρ^(1-p) := Real.rpow_pos_of_pos hρ _
  have pX : 0≤|X|^(p-2) := Real.rpow_nonneg (abs_nonneg _) _
  have powV : 0≤|v|^p := Real.rpow_nonneg (abs_nonneg _) _
  have pairUpper : P≤ε*(C*|X|^(p-2)*v^2+|v|^p) :=
    mul_le_mul_of_nonneg_left (paired_upper hp (by linarith only [hp₁])) hE.le
  have eV : ε^(1-p)*|V|^p=ε*|v|^p := by
    dsimp [v]
    rw [abs_div,abs_of_pos hE,Real.div_rpow (abs_nonneg _) hE.le,Real.rpow_sub hE,Real.rpow_one]
    ring
  have lightPower : (13/40)*ρ^(1-p)*ε*|v|^p≤R := by
    have bound := light_power (b:=-G) (V:=V) hp₀ hp₁ hη
    change (13/40)*ε^(1-p)*|V|^p≤_ at bound
    rw [mul_assoc (13/40:ℝ),eV] at bound
    have t := mul_le_mul_of_nonneg_left bound ρinv.le
    change _≤R at t
    nlinarith only [t]
  have ρcancel : ρ^(p-1)*ρ^(1-p)=1 := by
    rw [← Real.rpow_add hρ,show (p-1)+(1-p)=0 by ring,Real.rpow_zero]
  have rBound := (rho_bounds hp₀ hρ hρU).2
  constructor
  · have remainder : ρ^(p-1)+B≤13/40 := by dsimp [B]; linarith only [rBound]
    have bCond : 1+B*ρ^(1-p)≤(13/40)*ρ^(1-p) := by
      have H := mul_le_mul_of_nonneg_right remainder ρinv.le
      rwa [add_mul,ρcancel] at H
    have bCost := mul_le_mul_of_nonneg_right bCond (mul_nonneg hE.le powV)
    have maximum := scaled_quadratic_minus_power (X:=X) (v:=v) hp C₀
      (mul_pos (by norm_num : 0<B) ρinv)
    have loss := mul_le_mul_of_nonneg_right (small_light_loss hp₀ hp₁ hρ hρU)
      (Real.rpow_nonneg (abs_nonneg X) p)
    have pay := mul_le_mul_of_nonneg_left (maximum.trans loss) hE.le
    nlinarith only [pairUpper,lightPower,bCost,pay]
  · intro hG
    have hC := coefficient_upper hp hp₁
    have hQ := light_quadratic (b:=-G) (V:=V) hp hη
    change (p/4)*ε*|-G|^(p-2)*v^2≤_ at hQ
    rw [abs_neg] at hQ
    have qScaled := mul_le_mul_of_nonneg_left hQ ρinv.le
    change _≤R at qScaled
    have hq := Real.rpow_le_rpow (by positivity : 0≤(9/50:ℝ)*ρ*|X|) hG e₀
    have decomposition : ((9/50)*ρ*|X|)^(p-2) = (9/50:ℝ)^(p-2)*ρ^(p-2)*|X|^(p-2) := by
      rw [Real.mul_rpow (by positivity) (abs_nonneg _),Real.mul_rpow (by norm_num) hρ.le]
    have ρfactor : ρ^(1-p)*ρ^(p-2)=1/ρ := by
      rw [← Real.rpow_add hρ,show 1-p+(p-2)=(-1:ℝ) by ring,Real.rpow_neg_one,one_div]
    have factors : ((24/25)*(p/4)*ρ^(1-p))*((9/50:ℝ)^(p-2)*ρ^(p-2)*|X|^(p-2)) =
        (((24/25)*(p/4)/ρ)*(9/50:ℝ)^(p-2))*|X|^(p-2) := by
      calc
        _ = ((24/25)*(p/4)*(ρ^(1-p)*ρ^(p-2)))*((9/50:ℝ)^(p-2)*|X|^(p-2)) := by ring
        _ = _ := by rw [ρfactor]; ring
    have base : (77/32:ℝ)≤((24/25)*(p/4)/ρ)*(11/40) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hρ).2 (by nlinarith only [hρU,hp₀])
    have quad_coefficient : C≤((24/25)*(p/4)/ρ)*(9/50:ℝ)^(p-2) := hC.trans
      (base.trans (mul_le_mul_of_nonneg_left (total_cutoff_large hp₁) (by positivity)))
    have hGQuad : C*|X|^(p-2)≤(24/25)*(p/4)*ρ^(1-p)*|G|^(p-2) := by
      have h := mul_le_mul_of_nonneg_left hq (by positivity : 0≤(24/25)*(p/4)*ρ^(1-p))
      rw [decomposition,factors] at h
      exact (mul_le_mul_of_nonneg_right quad_coefficient pX).trans h
    have qMoment := mul_le_mul_of_nonneg_right hGQuad (mul_nonneg hE.le (sq_nonneg v))
    have cQ : C*|X|^(p-2)*(ε*v^2)≤(24/25)*R := qMoment.trans (by
      have reserve := mul_le_mul_of_nonneg_left qScaled (by norm_num : (0:ℝ)≤24/25)
      nlinarith only [reserve])
    have cP₀ : 1≤(1/25)*(13/40)*ρ^(1-p) := by
      have h := mul_le_mul_of_nonneg_right (show ρ^(p-1)≤(1/25)*(13/40) by
        linarith only [rBound]) ρinv.le
      rwa [ρcancel] at h
    have pMoment := mul_le_mul_of_nonneg_right cP₀ (mul_nonneg hE.le powV)
    have cP : ε*|v|^p≤(1/25)*R := by
      have reserve := mul_le_mul_of_nonneg_left lightPower (by norm_num : (0:ℝ)≤1/25)
      nlinarith only [pMoment,reserve]
    nlinarith only [pairUpper,cQ,cP]


end HlawkaDualTwoLightActivation068

end

section

open HlawkaDualTwoLightReserve

namespace HlawkaDualTwoLightActivation068

set_option autoImplicit false

theorem budget_reserve {r ρ ε θ : ℝ} (hr : 1≤r) (hρ : 0<ρ) (hρU : ρ≤17/233)
    (hPower : ρ^r≤3/250) (hε : 0≤ε) (hεU : ε≤1) (hθ : 0≤θ) (hθU : θ≤1) :
    let lam := (57/100:ℝ)*ε*θ
    let a := lam*ρ^r
    let y := ρ*(1-(1+a)^(-1/r))
    (1-θ/50)*(lam*ρ^(r+1))≤1-(1+y)^(-r) := by
  let lam := (57/100:ℝ)*ε*θ
  let a := lam*ρ^r
  let y := ρ*(1-(1+a)^(-1/r))
  change (1-θ/50)*(lam*ρ^(r+1))≤1-(1+y)^(-r)
  have hrp : 0<r := zero_lt_one.trans_le hr
  have invr : 0≤1/r := by positivity
  have invrU : 1/r≤1 := (div_le_iff₀ hrp).2 (by linarith only [hr])
  have lam₀ : 0≤lam := by dsimp [lam]; positivity
  have lamU : lam≤(57/100)*θ := by dsimp [lam]; nlinarith only [mul_nonneg (sub_nonneg.mpr hεU) hθ]
  have a₀ : 0≤a := mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _)
  have aU : a≤(57/100)*θ*(3/250) := by
    have h := mul_le_mul lamU hPower (Real.rpow_nonneg hρ.le _) (by positivity : 0≤(57/100:ℝ)*θ)
    dsimp only [a]
    nlinarith only [h]
  have y₀ : 0≤y := by
    dsimp [y]
    apply mul_nonneg hρ.le
    apply sub_nonneg.mpr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [a₀])
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hrp.le)
  have bracket := one_sub_negative_power_bracket invr a₀
  rw [show -(1/r)=-1/r by ring] at bracket
  have ryU : r*y≤ρ*a := by
    have h := mul_le_mul_of_nonneg_left bracket.2 (mul_nonneg hrp.le hρ.le)
    have eq : (r*ρ)*(1/r*a)=ρ*a := by field_simp [hrp.ne'] <;> ring
    rw [eq] at h
    dsimp [y]
    nlinarith only [h]
  have ry₀ : 0≤r*y := mul_nonneg hrp.le y₀
  have loss : 2*a+2*(r*y)≤θ/50 := by
    have h := mul_le_mul hρU aU a₀ (by norm_num : (0:ℝ)≤17/233)
    nlinarith only [h,ryU,aU,hθ]
  have factor₀ : 0≤1-2*(r*y) := by linarith only [loss,a₀,hθU]
  have aLower : (1/r)*a*(1-2*a)≤1-(1+a)^(-1/r) := by
    have h := mul_le_mul_of_nonneg_right (show 1/r+1≤2 by linarith only [invrU]) a₀
    exact (mul_le_mul_of_nonneg_left (show 1-2*a≤1-(1/r+1)*a by linarith only [h])
      (mul_nonneg invr a₀)).trans bracket.1
  have bind : ρ*a=lam*ρ^(r+1) := by dsimp only [a]; rw [Real.rpow_add hρ,Real.rpow_one]; ring
  have ryLower : lam*ρ^(r+1)*(1-2*a)≤r*y := by
    have h := mul_le_mul_of_nonneg_left aLower (mul_nonneg hrp.le hρ.le)
    have eq : (r*ρ)*(1/r*a*(1-2*a))=(ρ*a)*(1-2*a) := by field_simp [hrp.ne'] <;> ring
    rw [eq,bind] at h
    dsimp [y]
    nlinarith only [h]
  have lower := (one_sub_negative_power_bracket hrp.le y₀).1
  have ryBound : r*y*(1-2*(r*y))≤1-(1+y)^(-r) := by
    have h := mul_le_mul_of_nonneg_right (show r+1≤2*r by linarith only [hr]) y₀
    exact (mul_le_mul_of_nonneg_left (by linarith only [h]) ry₀).trans lower
  have multiplier : 1-θ/50≤(1-2*a)*(1-2*(r*y)) := by
    nlinarith only [loss,mul_nonneg a₀ ry₀]
  calc
    _ ≤ ((1-2*a)*(1-2*(r*y)))*(lam*ρ^(r+1)) :=
      mul_le_mul_of_nonneg_right multiplier (mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _))
    _ = (lam*ρ^(r+1)*(1-2*a))*(1-2*(r*y)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ryLower factor₀).trans ryBound

theorem small_total_reserve {p ρ θ ε δ X G H reserve : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hρ : 0<ρ) (hρU : ρ≤17/233)
    (hθ : 0≤θ) (hθU : θ≤1) (hε : 0≤ε) (hδ : |δ|=(1-θ)*ρ)
    (hH : (p/2)*|X|^(p-2)*(G-δ*X)^2≤H)
    (hReserve : (1-θ/50)*((57/100)*ε*θ*ρ^p)≤reserve)
    (hG : |G|<(9/50)*ρ*|X|) :
    (57/100)*ε*θ*|G|^p+ε*(11/25)*ρ^p*|X|^p≤ε*H+reserve*|X|^p := by
  let U := G-δ*X
  let u := |U|/(ρ*|X|)
  let D := ρ^p*|X|^p
  let m := (57/100:ℝ)*(1-1/50-1/100)
  have hp : 2<p := by linarith only [hp₀]
  have hX : 0 < |X| := lt_of_le_of_ne (abs_nonneg _) (by
    intro hz
    have hz' : |X|=0 := hz.symm
    rw [hz',mul_zero] at hG
    exact (abs_nonneg G).not_gt hG)
  have hDen : 0<ρ*|X| := mul_pos hρ hX
  have hXp : 0≤|X|^p := Real.rpow_nonneg hX.le _
  have hD : 0≤D := mul_nonneg (Real.rpow_nonneg hρ.le _) hXp
  have hGap : 1-9/50-θ≤u := by
    have triangle := abs_add_le G (-U)
    rw [show G+ -U=δ*X by dsimp [U]; ring,abs_neg,abs_mul,hδ] at triangle
    exact (le_div_iff₀ hDen).2 (by nlinarith only [triangle,hG])
  have hU : U^2=u^2*(ρ*|X|)^2 := by
    rw [← sq_abs U]
    dsimp [u]
    field_simp [hDen.ne']
  have combineX : |X|^(p-2)*|X|^2=|X|^p := by
    rw [← Real.rpow_two,← Real.rpow_add hX,show p-2+2=p by ring]
  have combineR : ρ^(p-2)*ρ^2=ρ^p := by
    rw [← Real.rpow_two,← Real.rpow_add hρ,show p-2+2=p by ring]
  have hρB := (rho_bounds hp₀ hρ hρU).1
  have hScale : 8*ρ^p≤(p/2)*ρ^2 := by
    have h := mul_le_mul_of_nonneg_right (show 8*ρ^(p-2)≤p/2 by linarith only [hρB,hp₀]) (sq_nonneg ρ)
    nlinarith only [h,congrArg (fun z : ℝ ↦ 8*z) combineR]
  have hHeavy : 8*u^2*D≤H := by
    have h := mul_le_mul_of_nonneg_right hScale (mul_nonneg (sq_nonneg u) hXp)
    calc
      _ ≤ (p/2)*ρ^2*(u^2*|X|^p) := by dsimp [D]; nlinarith only [h]
      _ = (p/2)*|X|^(p-2)*U^2 := by rw [hU,← combineX]; ring
      _ ≤ H := hH
  have small : |G|^p≤(1/100)*D := by
    have h := Real.rpow_le_rpow (abs_nonneg G) hG.le (show 0≤p by linarith only [hp])
    rw [Real.mul_rpow (by positivity) hX.le,Real.mul_rpow (by norm_num) hρ.le] at h
    have z := mul_le_mul_of_nonneg_right (total_cutoff_small hp₀) hD
    dsimp [D] at z ⊢
    nlinarith only [h,z]
  have m₀ : 0≤m := by norm_num [m]
  have range := mul_le_mul_of_nonneg_left hGap m₀
  have reserve_bound : (11/25:ℝ)≤8*u^2+m*θ := by
    have numerical : (11/25:ℝ)≤m*(1-9/50)-m^2/32 := by norm_num [m]
    nlinarith only [range,numerical,sq_nonneg (u-m/16)]
  have pay := mul_le_mul_of_nonneg_right reserve_bound (mul_nonneg hε hD)
  have hHeavy' := mul_le_mul_of_nonneg_left hHeavy hε
  have hG' := mul_le_mul_of_nonneg_left small (show 0≤(57/100:ℝ)*ε*θ by positivity)
  have hBudget : (49/50)*((57/100)*ε*θ*ρ^p)*|X|^p≤reserve*|X|^p := by
    have coeff : (49/50:ℝ)≤1-θ/50 := by linarith only [hθU]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right coeff (by positivity)).trans hReserve) hXp
  dsimp only [D,m] at pay hHeavy' hG'
  nlinarith only [pay,hHeavy',hG',hBudget]


end HlawkaDualTwoLightActivation068

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualTwoLightActivation055 (heavy_bounds)

namespace HlawkaDualTwoLightActivation068

set_option autoImplicit false

noncomputable def first_coefficient (p W s δ η : ℝ) : ℝ :=
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  s*(1+(57/100)*ε*θ*ρ^(p-1))^(-1/(p-1))

private theorem first_coefficient_bounds {p W s δ η : ℝ} (hp : 2<p) (hW : 0<W) (hs : 0<s)
    (hδ : |δ|≤s/W) (hη : |η|<1) :
    0<first_coefficient p W s δ η ∧ first_coefficient p W s δ η≤s := by
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  let A := (57/100:ℝ)*ε*θ*ρ^(p-1)
  have hρ : 0<ρ := div_pos hs hW
  have hE : 0<ε := sub_pos.mpr hη
  have hθ : 0≤θ := sub_nonneg.mpr ((div_le_iff₀ hρ).2 (by simpa using hδ))
  have hA : 0≤A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) hθ) (Real.rpow_nonneg hρ.le _)
  have hT : 0<1+A := by linarith
  have r : 0<p-1 := by linarith
  have exp : -(1:ℝ)/(p-1)≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) r.le
  change 0<s*(1+A)^(-1/(p-1)) ∧ s*(1+A)^(-1/(p-1))≤s
  exact ⟨mul_pos hs (Real.rpow_pos_of_pos hT _),
    mul_le_of_le_one_right hs.le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hA]) exp)⟩

private theorem activation_comparison {p W s δ η X G Y : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hW : 0<W) (hs : 0<s) (hm : W+s=1)
    (hρM : s/W≤17/233) (hδ : |δ|≤s/W) (hη : |η|<1) :
    let a := first_coefficient p W s δ η
    a^(1-p)*|G|^p+(1-a)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X))≤
      W^(1-p)*(|X|^p+heavy (divergence p X) δ (G-δ*X))+
      s^(1-p)*(|G|^p+heavy (divergence p (-G)) η (Y+η*G)) := by
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  let lam := (57/100:ℝ)*ε*θ
  let A := lam*ρ^(p-1)
  let a := first_coefficient p W s δ η
  let L := (1-a)/W
  let U := G-δ*X
  let V := Y+η*G
  let T := paired (divergence p X) δ η (Y+η*δ*X)
  let H := heavy (divergence p X) δ U
  let R := heavy (divergence p (-G)) η V
  let P := ε*paired (divergence p X) δ 0 (V/ε)
  have hp : 2<p := by linarith
  have hr : 0<p-1 := by linarith
  have hρ : 0<ρ := div_pos hs hW
  have hE : 0<ε := sub_pos.mpr hη
  have hE₁ : ε≤1 := by dsimp [ε]; linarith only [abs_nonneg η]
  have hθ : 0≤θ := sub_nonneg.mpr ((div_le_iff₀ hρ).2 (by simpa using hδ))
  have hθ₁ : θ≤1 := by
    dsimp [θ]
    linarith only [div_nonneg (abs_nonneg δ) hρ.le]
  have hDecomp : |δ|=(1-θ)*ρ := by dsimp [θ]; field_simp [hρ.ne'] <;> ring
  have hA : 0≤A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) hθ) (Real.rpow_nonneg hρ.le _)
  have Aa : a=s*(1+A)^(-1/(p-1)) := rfl
  obtain ⟨ha,haU⟩ := first_coefficient_bounds hp hW hs hδ hη
  have hsA : 0<1-a := by linarith only [hm,hW,haU]
  have hL₁ : 1≤L := (le_div_iff₀ hW).2 (by linarith only [hm,haU])
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have Lform : L=1+ρ*(1-(1+A)^(-1/(p-1))) := by
    dsimp only [L,ρ]
    rw [Aa]
    field_simp [hW.ne']
    nlinarith only [hm]
  have hδ₁ : |δ|<1 := hδ.trans_lt (hρM.trans_lt (by norm_num))
  have hHeavy := heavy_bounds (b:=X) (δ:=δ) (u:=U) hp hδ₁
  have hPower := heavy_power (b:=X) (δ:=δ) (u:=U) hp₀ hp₁ hδ₁
  have hLight := light_cost (δ := δ) (η := η) (X := X) (G := G) (V := V) hp₀ hp₁ hρ hρM hη
  have hRes : (1-θ/50)*(lam*ρ^p)≤1-L^(1-p) := by
    have h := budget_reserve (r := p-1) (by linarith) hρ hρM (rho_bounds hp₀ hρ hρM).2
      hE.le hE₁ hθ hθ₁
    change (1-θ/50)*(lam*ρ^(p-1+1))≤1-(1+ρ*(1-(1+A)^(-1/(p-1))))^(-(p-1)) at h
    rw [show p-1+1=p by ring,show -(p-1)=1-p by ring,← Lform] at h
    exact h
  have paid : lam*|G|^p+P≤ε*H+ρ^(1-p)*R+(1-L^(1-p))*|X|^p := by
    by_cases hG : (9/50)*ρ*|X|≤|G|
    · have heavyCost := heavy_comparison hp₀ hp₁ hρ hρM hθ hθ₁ hDecomp hHeavy.1 hPower
      rw [show δ*X+U=G by dsimp [U]; ring] at heavyCost
      have cost := mul_le_mul_of_nonneg_left heavyCost hE.le
      have reserve := mul_le_mul_of_nonneg_right hRes (Real.rpow_nonneg (abs_nonneg X) p)
      have light := hLight.2 hG
      change P≤ρ^(1-p)*R at light
      dsimp only [lam] at reserve ⊢
      nlinarith only [cost,reserve,light]
    · have heavyCost := small_total_reserve hp₀ hρ hρM hθ hθ₁ hE.le hDecomp hHeavy.1 hRes
        (lt_of_not_ge hG)
      have light := hLight.1
      change P≤ρ^(1-p)*R+ε*(11/25)*ρ^p*|X|^p at light
      dsimp only [lam]
      nlinarith only [heavyCost,light]
  have hPR := paired_perturb (δ := δ) (η := η) (u := U) (v := V)
    (divergence_convex (g := X) hp) hδ₁ hη
  rw [show V-η*U=Y+η*δ*X by dsimp [V,U]; ring] at hPR
  change T≤ |η| * H+P at hPR
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ₁
  have hT : 0≤T := heavy_nonneg hp hPair
  have c : L^(1-p)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by linarith)
  have hScaled := mul_le_of_le_one_left hT c
  have hEH : ε*H+|η| * H=H := by dsimp [ε]; ring
  have normalized : lam*|G|^p+L^(1-p)*(|X|^p+T)≤|X|^p+H+ρ^(1-p)*R := by
    nlinarith only [hPR,hScaled,paid,hEH]
  have coefL : W^(1-p)*L^(1-p)=(1-a)^(1-p) := by
    rw [← Real.mul_rpow hW.le hL.le,show W*L=1-a by dsimp [L]; field_simp [hW.ne']]
  have coefR : W^(1-p)*ρ^(1-p)=s^(1-p) := by
    rw [← Real.mul_rpow hW.le hρ.le,show W*ρ=s by dsimp [ρ]; field_simp [hW.ne']]
  have coefA : a^(1-p)=s^(1-p)+lam*W^(1-p) := by
    have aBase : 0<1+A := by linarith
    rw [Aa,Real.mul_rpow hs.le (Real.rpow_nonneg aBase.le _),← Real.rpow_mul aBase.le,
      show (-1/(p-1))*(1-p)=1 by field_simp [hr.ne'] <;> ring,Real.rpow_one]
    have aρ : s^(1-p)*ρ^(p-1)=W^(1-p) := by
      dsimp [ρ]
      rw [Real.div_rpow hs.le hW.le,show 1-p=-(p-1) by ring,Real.rpow_neg hs.le,Real.rpow_neg hW.le]
      field_simp [(Real.rpow_pos_of_pos hs (p-1)).ne',(Real.rpow_pos_of_pos hW (p-1)).ne']
    have hAρ := congrArg (fun x : ℝ ↦ lam*x) aρ
    dsimp only [A]
    nlinarith only [hAρ]
  have h := mul_le_mul_of_nonneg_left normalized (Real.rpow_nonneg hW.le (1-p))
  change a^(1-p)*|G|^p+(1-a)^(1-p)*(|X|^p+T)≤W^(1-p)*(|X|^p+H)+s^(1-p)*(|G|^p+R)
  rw [coefA,← coefL,← coefR]
  nlinarith only [h]

theorem cap_one_moment_budget {p w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hHalf₀ : w₀≤1/2) (hHalf₁ : w₁≤1/2) (hWsum : w₀+w₁+w₂+w₃=1) (hS : w₂+w₃≤17/250) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1 ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  let s := w₂+w₃
  let W := w₀+w₁
  let δ := (w₀-w₁)/W
  let η := (w₂-w₃)/s
  let a₁ := first_coefficient p W s δ η
  let a₂ := (1-a₁)*((1-η*δ)/2)
  let a₃ := (1-a₁)*((1+η*δ)/2)
  have hp : 2<p := by linarith
  have hs : 0<s := add_pos hw₂ hw₃
  have hW : 0<W := add_pos hw₀ hw₁
  have hsum : W+s=1 := by dsimp [W,s]; linarith only [hWsum]
  have hρ : s/W≤17/233 := (div_le_iff₀ hW).2 (by linarith only [hS,hsum])
  have hδ : |δ|≤s/W := by
    dsimp [δ]
    rw [abs_div,abs_of_pos hW]
    apply div_le_div_of_nonneg_right _ hW.le
    rw [abs_le]
    dsimp [s]
    exact ⟨by linarith only [hHalf₁,hWsum],by linarith only [hHalf₀,hWsum]⟩
  have hδ₁ : |δ|<1 := hδ.trans_lt (hρ.trans_lt (by norm_num))
  have hη : |η|<1 := by
    dsimp [η]
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,one_mul,abs_lt]
    dsimp [s]
    exact ⟨by linarith only [hw₂],by linarith only [hw₃]⟩
  obtain ⟨ha₁,ha₁U⟩ := first_coefficient_bounds hp hW hs hδ hη
  have hA : 0<1-a₁ := by linarith only [ha₁U,hsum,hW]
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ₁
  have hA₂ : 0<a₂ := mul_pos hA (by
    have h := (abs_lt.mp hPair).1
    exact div_pos (show 0<1-η*δ by nlinarith only [h]) (by norm_num))
  have hA₃ : 0<a₃ := mul_pos hA (by
    have h := (abs_lt.mp hPair).2
    exact div_pos (show 0<1+η*δ by nlinarith only [h]) (by norm_num))
  have hSumA : a₁+a₂+a₃=1 := by dsimp only [a₂,a₃]; ring
  refine ⟨a₁,a₂,a₃,ha₁,hA₂,hA₃,hSumA,?_⟩
  intro f₀ f₁ f₂ f₃ hSum
  let X := f₀-f₁
  let G := f₀+f₁
  let Y := f₂-f₃
  have rows₀ := power_pair_identity (g := X) (d := G) (p := p) hW hδ₁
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
  have pairs := power_pair_identity (g := X) (d := Y) (p := p) hA hPair
  have pairEq : a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p=
      (1-a₁)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X)) := by
    rw [show (X+Y)/2=f₀+f₂ by dsimp [X,Y]; linarith only [hSum],
      show (X-Y)/2=f₀+f₃ by dsimp [X,Y]; linarith only [hSum],
      show Y-(-η*δ)*X=Y+η*δ*X by ring] at pairs
    simpa only [a₂,a₃,paired,neg_mul,← sub_eq_add_neg,sub_neg_eq_add] using pairs
  have h := activation_comparison (δ := δ) (η := η) (X := X) (G := G) (Y := Y)
    hp₀ hp₁ hW hs hsum hρ hδ hη
  change a₁^(1-p)*|G|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤_
  nlinarith only [h,rows₀,rows₁,pairEq]


end HlawkaDualTwoLightActivation068

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaDualTwoLightActivation068 HlawkaDualTwoLightScalar

namespace HlawkaDualTwoLightActivation068

set_option autoImplicit false

theorem two_light_any_pair {p : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHalf : ∀ i,w i≤1/2)
    (hTail : w 2+w 3≤17/250 ∨ w 1+w 3≤17/250 ∨ w 2+w 1≤17/250) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp : 1<p := by linarith only [hp₀]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp])).2 (by ring_nf; linarith only)
  have hK := one_le_cyclicConstant hp
  have hJ := HlawkaDualInterpolation.light_cap_lower hq hK (hw 0).le (hHalf 0)
  have hInv : 1/cyclicConstant p≤1 := by
    exact (div_le_iff₀ (zero_lt_one.trans_le hK)).2 (by simpa only [one_mul] using hK)
  have nonneg := mul_nonneg (zero_le_one.trans hq)
    (mul_nonneg (show 0≤1-2*w 0 by linarith only [hHalf 0]) (sub_nonneg.mpr hInv))
  have hCap : 1≤w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1)) :=
    (by linarith only [nonneg] : 1≤1+p/(p-1)*((1-2*w 0)*(1-1/cyclicConstant p))).trans hJ
  have hsum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using hMass
  apply scalar_budget_of_four hp w hw
  rcases hTail with h | h | h
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 1) (hw 2) (hw 3)
      (hHalf 0) (hHalf 1) hsum h
    exact ⟨a,b,c,ha,hb,hc,hA.le.trans hCap,hF⟩
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 2) (hw 1) (hw 3)
      (hHalf 0) (hHalf 2) (by linarith only [hsum]) h
    refine ⟨b,a,c,hb,ha,hc,by linarith only [hA,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₂ f₁ f₃ (by linarith only [hf])
    linarith only [h]
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 3) (hw 2) (hw 1)
      (hHalf 0) (hHalf 3) (by linarith only [hsum]) h
    refine ⟨c,b,a,hc,hb,ha,by linarith only [hA,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₃ f₂ f₁ (by linarith only [hf])
    linarith only [h]

theorem two_light_any_pair_from_threshold {p : ℝ} (hp₀ : Real.log 3/Real.log (3/2)≤p) (hp₁ : p≤11/4)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHalf : w 0≤1/2)
    (hLight : ∀ i,i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0)
    (hTail : w 2+w 3≤17/250 ∨ w 1+w 3≤17/250 ∨ w 2+w 1≤17/250) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp₂ := HlawkaDualTwoLightActivationScalar.activation_lower.trans hp₀
  have hp : 1<p := by linarith only [hp₂]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp])).2 (by ring_nf; linarith only)
  have hK := one_le_cyclicConstant hp
  have hFactor := Real.rpow_le_one_of_one_le_of_nonpos
    (show 1≤2*cyclicConstant p-1 by linarith only [hK]) (show 1-p/(p-1)≤0 by linarith only [hq])
  refine two_light_any_pair hp₂ hp₁ w hw hMass (fun i ↦ ?_) hTail
  by_cases h : i=0
  · simpa only [h] using hHalf
  exact (hLight i h).trans ((mul_le_of_le_one_left (hw 0).le hFactor).trans hHalf)


end HlawkaDualTwoLightActivation068

end

section

namespace HlawkaDualTwoLightJoint128

set_option autoImplicit false

private theorem upper_rpow (m n : ℕ) (hn : 0<n) {x y e : ℝ}
    (hx : 0≤x) (hy : 0≤y) (he : e*(n:ℝ)=(m:ℝ)) (h : x^m≤y^n) : x^e≤y := by
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hy (show 0<(n:ℝ) by exact_mod_cast hn)).1
  rw [← Real.rpow_mul hx,he,Real.rpow_natCast,Real.rpow_natCast]
  exact h

theorem rho_bounds {p ρ : ℝ} (hp : (27/10:ℝ)≤p) (hρ : 0<ρ) (hρU : ρ≤16/109) :
    ρ^(p-2)≤263/1000 ∧ ρ^(p-1)≤39/1000 := by
  have one := hρU.trans (by norm_num : (16/109:ℝ)≤1)
  have first : (16/109:ℝ)^(7/10:ℝ)≤263/1000 :=
    upper_rpow 7 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have second : (16/109:ℝ)^(17/10:ℝ)≤39/1000 :=
    upper_rpow 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨(Real.rpow_le_rpow_of_exponent_ge hρ one (show 7/10≤p-2 by linarith only [hp])).trans
      ((Real.rpow_le_rpow hρ.le hρU (by norm_num : (0:ℝ)≤7/10)).trans first),
    (Real.rpow_le_rpow_of_exponent_ge hρ one (show 17/10≤p-1 by linarith only [hp])).trans
      ((Real.rpow_le_rpow hρ.le hρU (by norm_num : (0:ℝ)≤17/10)).trans second)⟩

theorem total_cutoff_small {p : ℝ} (hp : (27/10:ℝ)≤p) : (11/50:ℝ)^p≤17/1000 := by
  have base : (11/50:ℝ)^(27/10:ℝ)≤17/1000 :=
    upper_rpow 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp).trans base

theorem total_cutoff_large {p : ℝ} (hp : p≤11/4) : (8/25:ℝ)≤(11/50:ℝ)^(p-2) := by
  have base : (8/25:ℝ)≤(11/50:ℝ)^(3/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ)≤8/25) (Real.rpow_nonneg (by norm_num) _)
      (by decide : (4:ℕ)≠0)).1
    rw [show ((11/50:ℝ)^(3/4:ℝ))^4=(11/50:ℝ)^3 by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (3/4:ℝ)*(4:ℕ)=(3:ℕ) by norm_num,
        Real.rpow_natCast]]
    norm_num
  exact base.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show p-2≤3/4 by linarith only [hp]))

private theorem loss_endpoint_128 :
    (21/32:ℝ)*((7/4)/(541/1000))^(8/3:ℝ)*(16/109:ℝ)^(23/12:ℝ)≤199/500 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (12:ℕ)≠0)).1
  rw [mul_pow,mul_pow,show (((7/4:ℝ)/(541/1000))^(8/3:ℝ))^12=((7/4:ℝ)/(541/1000))^32 by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (8/3:ℝ)*(12:ℕ)=(32:ℕ) by norm_num,
      Real.rpow_natCast],
    show (((16/109:ℝ)^(23/12:ℝ))^12)=(16/109:ℝ)^23 by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),show (23/12:ℝ)*(12:ℕ)=(23:ℕ) by norm_num,
        Real.rpow_natCast]]
  norm_num

private theorem normalized_loss {p ρ R B : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hρ : 0<ρ) (hρU : ρ≤R) (r1 : R≤1) (b0 : 0<B)
    (hRatio : R*((7/4)/B)≤1)
    (hEnd : (21/32:ℝ)*((7/4)/B)^(8/3:ℝ)*R^(23/12:ℝ)≤199/500) :
    let e := (2:ℝ)/(p-2)
    ((p-1)*(p-2)/2)*((p-1)/B)^e*ρ^(2-p+e)≤199/500 := by
  let e := (2:ℝ)/(p-2)
  let a := (p-1)/B
  let aMax := (7/4)/B
  let c := (p-1)*(p-2)/2
  change c*a^e*ρ^(2-p+e)≤199/500
  have hP : 2<p := by linarith only [hp₀]
  have r0 : 0<R := hρ.trans_le hρU
  have a0 : 0<a := div_pos (by linarith only [hP]) b0
  have aM : a≤aMax := div_le_div_of_nonneg_right (by linarith only [hp₁]) b0.le
  have e0 : (8/3:ℝ)≤e := by
    apply (le_div_iff₀ (show 0<p-2 by linarith only [hP])).2
    linarith only [hp₁]
  have exp : 0≤2-p+e := by linarith only [hp₁,e0]
  have c0 : 0≤c := div_nonneg (mul_nonneg (by linarith only [hP]) (by linarith only [hP])) (by norm_num)
  have cBound : c≤21/32 := by
    have this := mul_le_mul (show p-1≤7/4 by linarith only [hp₁])
      (show p-2≤3/4 by linarith only [hp₁]) (show 0≤p-2 by linarith only [hP]) (by norm_num)
    dsimp [c]
    linarith only [this]
  have repr : a^e*R^(2-p+e)=R^(2-p)*(R*a)^e := by
    rw [Real.mul_rpow r0.le a0.le,Real.rpow_add r0]
    ring
  have repMax : R^(-3/4:ℝ)*(R*aMax)^(8/3:ℝ)=aMax^(8/3:ℝ)*R^(23/12:ℝ) := by
    rw [Real.mul_rpow r0.le (a0.le.trans aM),←mul_assoc,←Real.rpow_add r0]
    norm_num <;> ring
  have bndR := Real.rpow_le_rpow_of_exponent_ge r0 r1 (show (-3/4:ℝ)≤2-p by linarith only [hp₁])
  have ratioBound : (R*a)^e≤(R*aMax)^(8/3:ℝ) := by
    refine (Real.rpow_le_rpow (mul_nonneg r0.le a0.le) (mul_le_mul_of_nonneg_left aM r0.le)
      (by linarith only [e0])).trans ?_
    exact Real.rpow_le_rpow_of_exponent_ge (mul_pos r0 (a0.trans_le aM)) hRatio e0
  calc
    _ ≤ c*(a^e*R^(2-p+e)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hρU exp)
        (mul_nonneg c0 (Real.rpow_nonneg a0.le _))
    _ = c*(R^(2-p)*(R*a)^e) := by rw [repr]
    _ ≤ (21/32)*(R^(-3/4:ℝ)*(R*aMax)^(8/3:ℝ)) := mul_le_mul cBound
      (mul_le_mul bndR ratioBound (Real.rpow_nonneg (mul_nonneg r0.le a0.le) _)
        (Real.rpow_nonneg r0.le _))
      (mul_nonneg (Real.rpow_nonneg r0.le _) (Real.rpow_nonneg (mul_nonneg r0.le a0.le) _)) (by norm_num)
    _ = (21/32)*aMax^(8/3:ℝ)*R^(23/12:ℝ) := by rw [repMax]; ring
    _ ≤ _ := hEnd

private theorem small_loss_of_endpoint {p ρ R B : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hρU : ρ≤R) (hR : R≤1) (B0 : 0<B)
    (hRatio : R*((7/4)/B)≤1)
    (hEnd : (21/32:ℝ)*((7/4)/B)^(8/3:ℝ)*R^(23/12:ℝ)≤199/500) :
    let C := p*(p-1)/2
    (1-2/p)*C*(2*C/(p*(B*ρ^(1-p))))^(2/(p-2))≤(199/500)*ρ^p := by
  dsimp only
  let e := (2:ℝ)/(p-2)
  let C := p*(p-1)/2
  change (1-2/p)*C*(2*C/(p*(B*ρ^(1-p))))^e≤(199/500)*ρ^p
  have hp : 2<p := by linarith only [hp₀]
  have p0 : 0<p := by linarith only [hp]
  have coeff : (1-2/p)*C=(p-1)*(p-2)/2 := by dsimp [C]; field_simp [p0.ne'] <;> ring
  have quotient : 2*C/(p*(B*ρ^(1-p)))=((p-1)/B)*ρ^(p-1) := by
    rw [show 1-p=-(p-1) by ring,Real.rpow_neg hρ.le]
    dsimp only [C]
    field_simp [p0.ne',B0.ne',(Real.rpow_pos_of_pos hρ (p-1)).ne'] <;> ring
  have exp : (p-1)*e=(2-p+e)+p := by
    dsimp [e]
    field_simp [show p-2≠0 by linarith only [hp]]
    ring
  rw [coeff,quotient,Real.mul_rpow (div_nonneg (by linarith only [hp]) B0.le) (Real.rpow_nonneg hρ.le _),
    ← Real.rpow_mul hρ.le,exp,Real.rpow_add hρ,← mul_assoc]
  simpa only [mul_assoc,e] using
    mul_le_mul_of_nonneg_right (normalized_loss hp₀ hp₁ hρ hρU hR B0 hRatio hEnd) (Real.rpow_nonneg hρ.le p)

theorem small_light_loss {p ρ : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hρ : 0<ρ) (hρU : ρ≤16/109) :
    let C := p*(p-1)/2
    (1-2/p)*C*(2*C/(p*((541/1000)*ρ^(1-p))))^(2/(p-2))≤(199/500)*ρ^p :=
  small_loss_of_endpoint hp₀ hp₁ hρ hρU (by norm_num) (by norm_num) (by norm_num) loss_endpoint_128


end HlawkaDualTwoLightJoint128

end

section

open HlawkaDualTwoLightPower HlawkaTwoPlusTwo

namespace HlawkaDualTwoLightJoint128

set_option autoImplicit false

private theorem shape {p θ : ℝ} (hp : (27/10:ℝ)≤p) (hθ : 0≤θ) (hT : θ≤1) :
    θ*(1-θ)^(p-2)≤(1/3:ℝ) := by
  let u := 1-θ
  have hu : 0≤u := sub_nonneg.mpr hT
  have hu1 : u≤1 := by dsimp [u]; linarith only [hθ]
  have relax := Real.rpow_le_rpow_of_exponent_ge' hu hu1 (by norm_num : (0:ℝ)≤2/3)
    (show (2/3:ℝ)≤p-2 by linarith only [hp])
  refine (mul_le_mul_of_nonneg_left relax hθ).trans ?_
  apply (pow_le_pow_iff_left₀ (mul_nonneg hθ (Real.rpow_nonneg hu _)) (by norm_num)
    (by decide : (3:ℕ)≠0)).1
  have power : (u^(2/3:ℝ))^3=u^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hu,show (2/3:ℝ)*(3:ℕ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  rw [mul_pow,power]
  have cube : θ^3≤θ^2 := by nlinarith only [mul_nonneg (sq_nonneg θ) hu]
  have sq : θ^2≤θ := by nlinarith only [mul_nonneg hθ hu]
  have fact : 108/3125-θ^3*u^2=(5*θ-3)^2*(100*θ^2+40*θ+12-125*θ^3)/3125 := by
    dsimp [u]
    ring
  have nonneg : 0≤100*θ^2+40*θ+12-125*θ^3 := by linarith only [cube,sq,hθ]
  have r := div_nonneg (mul_nonneg (sq_nonneg (5*θ-3)) nonneg) (by norm_num : (0:ℝ)≤3125)
  rw [←fact] at r
  linarith only [r]

private theorem delta_power {ρ θ δ r : ℝ} (hr : 2≤r) (hρ : 0<ρ) (hθ : 0≤θ) (hT : θ≤1)
    (hδ : |δ|=(1-θ)*ρ) : |δ|^r≤(1-θ)^2*ρ^r := by
  have u := sub_nonneg.mpr hT
  have h := Real.rpow_le_rpow_of_exponent_ge' u (by linarith only [hθ] : 1-θ≤1)
    (by norm_num : (0:ℝ)≤2) hr
  rw [Real.rpow_two] at h
  rw [hδ,Real.mul_rpow u hρ.le]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hρ.le _)

private theorem delta_cube {ρ θ δ r : ℝ} (hr : 3≤r) (hρ : 0<ρ) (hθ : 0≤θ) (hT : θ≤1)
    (hδ : |δ|=(1-θ)*ρ) : |δ|^r≤(1-θ)^3*ρ^r := by
  have u := sub_nonneg.mpr hT
  have h := Real.rpow_le_rpow_of_exponent_ge' u (by linarith only [hθ] : 1-θ≤1)
    (by norm_num : (0:ℝ)≤3) hr
  have cube : (1-θ)^(3:ℝ)=(1-θ)^(3:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1-θ) 3
  rw [cube] at h
  rw [hδ,Real.mul_rpow u hρ.le]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hρ.le _)

private theorem complete_linear {p X U δ ell : ℝ} (hp : 2<p) :
    ell*p*|δ|^(p-1)*|X|^(p-1)*|U| ≤
      (1/25)*|X|^(p-2)*U^2+((ell*p)^2/(4*(1/25)))*|δ|^(2*p-2)*|X|^p := by
  let a := |X|^((p-2)/2)*|U|
  let b := ell*p*|δ|^(p-1)*|X|^(p/2)
  have power : |X|^((p-2)/2)*|X|^(p/2)=|X|^(p-1) := by
    rw [←Real.rpow_add_of_nonneg (abs_nonneg X) (by linarith only [hp]) (by linarith only [hp]),
      show (p-2)/2+p/2=p-1 by ring]
  have prod : a*b=ell*p*|δ|^(p-1)*|X|^(p-1)*|U| := by rw [←power]; dsimp [a,b]; ring
  have aSq : a^2=|X|^(p-2)*U^2 := by
    dsimp [a]
    rw [mul_pow,sq_abs,←Real.rpow_two,←Real.rpow_mul (abs_nonneg X),show (p-2)/2*2=p-2 by ring]
  have dSq : (|δ|^(p-1))^2=|δ|^(2*p-2) := by
    rw [←Real.rpow_two,←Real.rpow_mul (abs_nonneg δ),show (p-1)*2=2*p-2 by ring]
  have xSq : (|X|^(p/2))^2=|X|^p := by
    rw [←Real.rpow_two,←Real.rpow_mul (abs_nonneg X),show p/2*2=p by ring]
  have bSq : b^2=(ell*p)^2*|δ|^(2*p-2)*|X|^p := by dsimp [b]; rw [mul_pow,mul_pow,dSq,xSq]
  calc
    _ = a*b := prod.symm
    _ ≤ a*b+(1/25)*(a-b/(2*(1/25)))^2 :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = (1/25)*a^2+b^2/(4*(1/25)) := by ring
    _ = _ := by rw [aSq,bSq]; ring

theorem heavy_comparison {p X U δ ρ θ H : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hρU : ρ≤16/109)
    (hθ : 0≤θ) (hT : θ≤1) (hDominant : (15/32:ℝ)≤θ) (hδ : |δ|=(1-θ)*ρ)
    (hQuad : (p/2)*|X|^(p-2)*U^2≤H) (hPower : (13/20)*|U|^p≤H) :
    (57/100)*θ*|δ*X+U|^p≤H+(1-(13/250)*θ)*((57/100)*θ*ρ^p)*|X|^p := by
  let ell := (57/100:ℝ)*θ
  let C := p*(p-1)/2
  let E := (1/25:ℝ)
  let L := (57/100:ℝ)*p^2*ρ^(p-2)/(4*E)
  let u := 1-θ
  change ell*|δ*X+U|^p≤H+(1-(13/250)*θ)*(ell*ρ^p)*|X|^p
  have hp : 2<p := by linarith only [hp₀]
  have pp : 0<p := by linarith only [hp]
  have ell0 : 0≤ell := by dsimp [ell]; positivity
  have ellU : ell≤57/100 := by dsimp [ell]; linarith only [hT]
  have hC := HlawkaDualTwoLightActivation055.coefficient_upper hp hp₁
  have C0 : 0≤C := div_nonneg (mul_nonneg pp.le (by linarith only [hp])) (by norm_num)
  have er0 := Real.rpow_nonneg hρ.le (p-2)
  have θshape := shape hp₀ hθ hT
  have u0 : 0≤u := sub_nonneg.mpr hT
  have rhoE := (rho_bounds hp₀ hρ hρU).1
  have facBound : ell*C*|δ|^(p-2)+E≤(3/25)*(p/2) := by
    rw [hδ,Real.mul_rpow u0 hρ.le]
    have bulk := mul_le_mul hC rhoE er0 (by norm_num : (0:ℝ)≤77/32)
    have f := mul_le_mul θshape bulk (mul_nonneg C0 er0) (by norm_num : (0:ℝ)≤1/3)
    calc
      _ = (57/100)*(θ*(1-θ)^(p-2)*(p*(p-1)/2*ρ^(p-2)))+E := by dsimp [ell,C,u]; ring
      _ ≤ (57/100)*(1/3*(77/32*(263/1000)))+E :=
        add_le_add (mul_le_mul_of_nonneg_left f (by norm_num)) (le_refl E)
      _ ≤ (3/25)*(27/20) := by norm_num [E]
      _ ≤ _ := by linarith only [hp₀]
  have eX := Real.rpow_nonneg (abs_nonneg X) (p-2)
  have pU := Real.rpow_nonneg (abs_nonneg U) p
  have upper := HlawkaDualPairQuadratic.remainder_upper (b:=δ*X) (h:=U) hp (by linarith only [hp₁])
  rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at upper
  have hSpendQ := mul_le_mul_of_nonneg_left hQuad (by norm_num : (0:ℝ)≤3/25)
  have hSpendP := mul_le_mul_of_nonneg_left hPower (by norm_num : (0:ℝ)≤22/25)
  have scalar := mul_le_mul_of_nonneg_right facBound (mul_nonneg eX (sq_nonneg U))
  have powerSpend := mul_le_mul_of_nonneg_right (show ell≤(22/25)*(13/20) by linarith only [ellU]) pU
  have paid : ell*divergence p (δ*X) U+E*|X|^(p-2)*U^2≤H := by
    change divergence p (δ*X) U≤C*(|δ|^(p-2)*|X|^(p-2))*U^2+|U|^p at upper
    calc
      _ ≤ ell*(C*(|δ|^(p-2)*|X|^(p-2))*U^2+|U|^p)+E*|X|^(p-2)*U^2 :=
        add_le_add (mul_le_mul_of_nonneg_left upper ell0) (le_refl _)
      _ = (ell*C*|δ|^(p-2)+E)*(|X|^(p-2)*U^2)+ell*|U|^p := by ring
      _ ≤ (3/25)*(p/2)*(|X|^(p-2)*U^2)+(22/25)*(13/20)*|U|^p := add_le_add scalar powerSpend
      _ ≤ _ := by nlinarith only [hSpendQ,hSpendP]
  have signedAbs : |signedPower (p-1) (δ*X)|=|δ|^(p-1)*|X|^(p-1) := by
    have exponent : 1<p-1 := by linarith only [hp]
    rw [HlawkaDualTwoLightActivation055.signedPower_factor exponent,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (δ*X)) _),mul_comm |δ*X|,
      ← Real.rpow_add_one' (abs_nonneg (δ*X)) (by linarith only [hp] : p-1-1+1≠0),
      show p-1-1+1=p-1 by ring,abs_mul,Real.mul_rpow (abs_nonneg δ) (abs_nonneg X)]
  have linear := le_abs_self (signedPower (p-1) (δ*X)*U)
  rw [abs_mul (signedPower (p-1) (δ*X)),signedAbs] at linear
  have scaled := mul_le_mul_of_nonneg_left linear (mul_nonneg ell0 pp.le)
  have completed := complete_linear (X:=X) (U:=U) (δ:=δ) (ell:=ell) hp
  have dp := delta_power hp.le hρ hθ hT hδ
  have dc := delta_cube (show 3≤2*p-2 by linarith only [hp₀]) hρ hθ hT hδ
  have e : ρ^(2*p-2)=ρ^p*ρ^(p-2) := by rw [←Real.rpow_add hρ,show p+(p-2)=2*p-2 by ring]
  rw [e] at dc
  have pSq : p^2≤(11/4:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) (show 0≤p+11/4 by positivity)]
  have Lbound : L≤71/10 := by
    have h := mul_le_mul pSq rhoE er0 (sq_nonneg (11/4:ℝ))
    calc
      _ = ((57/100)/(4*E))*(p^2*ρ^(p-2)) := by dsimp [L]; ring
      _ ≤ ((57/100)/(4*E))*((11/4:ℝ)^2*(263/1000)) :=
        mul_le_mul_of_nonneg_left h (by norm_num [E])
      _ ≤ _ := by norm_num [E]
  have shapeLoss : u^2+L*(u^3*θ)≤1-(13/250)*θ := by
    have hu : u≤17/32 := by dsimp [u]; linarith only [hDominant]
    have huSq : u^2≤(17/32:ℝ)^2 := (sq_le_sq₀ u0 (by norm_num)).2 hu
    have uTheta : u*θ≤1/4 := by dsimp [u]; nlinarith only [sq_nonneg (θ-1/2)]
    have hCube : u^3*θ≤(17/32:ℝ)^2*(1/4) := by
      have z := mul_le_mul huSq uTheta (mul_nonneg u0 hθ) (by positivity)
      nlinarith only [z]
    have hProduct := mul_le_mul Lbound hCube (mul_nonneg (pow_nonneg u0 3) hθ) (by norm_num : (0:ℝ)≤71/10)
    nlinarith only [hProduct,huSq,hT]
  have capCross : ((ell*p)^2/(4*E))*|δ|^(2*p-2)≤u^3*(L*θ)*(ell*ρ^p) := by
    calc
      _ ≤ ((ell*p)^2/(4*E))*(u^3*(ρ^p*ρ^(p-2))) :=
        mul_le_mul_of_nonneg_left dc (by dsimp [E]; positivity)
      _ = _ := by dsimp [ell,L]; ring
  have total : ell*|δ|^p+((ell*p)^2/(4*E))*|δ|^(2*p-2)≤(1-(13/250)*θ)*(ell*ρ^p) := by
    have left := mul_le_mul_of_nonneg_left dp ell0
    have right := mul_le_mul_of_nonneg_right shapeLoss (mul_nonneg ell0 (Real.rpow_nonneg hρ.le p))
    nlinarith only [left,capCross,right]
  have bind : ell*|δ*X+U|^p=ell*divergence p (δ*X) U+
      ell*p*signedPower (p-1) (δ*X)*U+ell*|δ|^p*|X|^p := by
    unfold divergence
    rw [abs_mul,Real.mul_rpow (abs_nonneg δ) (abs_nonneg X)]
    ring
  have rem := mul_le_mul_of_nonneg_right total (Real.rpow_nonneg (abs_nonneg X) p)
  dsimp only [E] at paid completed rem
  nlinarith only [bind,scaled,completed,paid,rem]


end HlawkaDualTwoLightJoint128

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

open Set HlawkaDualTwoLightJointPower HlawkaDualHalfFarRational

namespace HlawkaDualTwoLightJointCompact

set_option autoImplicit false

private theorem lower_power {x a : ℚ} {n d : ℕ} (hd : 0<d)
    (hx : 0≤x) (ha : 0≤a) (hpow : a^d≤x^n) :
    (a:ℝ)≤(x:ℝ)^((n:ℝ)/d) := by
  have hx' : (0:ℝ)≤x := by exact_mod_cast hx
  have ha' : (0:ℝ)≤a := by exact_mod_cast ha
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  apply (pow_le_pow_iff_left₀ ha' (Real.rpow_nonneg hx' _) hd.ne').1
  rw [show ((x:ℝ)^((n:ℝ)/d))^d=(x:ℝ)^n by
    calc
      _ = ((x:ℝ)^((n:ℝ)/d))^(d:ℝ) := (Real.rpow_natCast _ d).symm
      _ = _ := by rw [←Real.rpow_mul hx',div_mul_cancel₀ _ hd',Real.rpow_natCast]]
  exact_mod_cast hpow

private theorem bound_positives {x y z p : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hx : 0≤x) (hxy : x≤y) (lo : z≤x^(27/10:ℝ)) (hi : z≤x^(11/4:ℝ)) : z≤y^p := by
  refine le_trans ?_ (Real.rpow_le_rpow hx hxy (by linarith only [hp₀]))
  by_cases hx₁ : x≤1
  · exact hi.trans (Real.rpow_le_rpow_of_exponent_ge' hx hx₁ (by linarith only [hp₀]) hp₁)
  · exact lo.trans (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx₁) hp₀)

def Cell.Valid (l u a b c : ℚ) : Prop :=
  let x := l+1
  let y := 5/11-u
  let z := max |l| |u|
  0≤x ∧ 0≤y ∧ z≤1 ∧ 0≤a ∧ 0≤b ∧ 0≤c ∧
    a^10≤x^27 ∧ a^4≤x^11 ∧ b^10≤y^27 ∧ b^4≤y^11 ∧ z^27≤c^10 ∧
    29/50≤(a+(11/5)*b-(16/5)*c)/2

instance (l u a b c : ℚ) : Decidable (Cell.Valid l u a b c) := by
  unfold Cell.Valid
  infer_instance

theorem Cell.sound {l u a b c : ℚ} {x p : ℝ} (h : Cell.Valid l u a b c)
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hx : x∈Icc (l:ℝ) (u:ℝ)) :
    (29/50:ℝ)≤joint p (5/11) x := by
  obtain ⟨nonnegL,nonnegU,normU,a0,b0,c0,a10,a4,b10,b4,c10,endGap⟩ := h
  have l1 : (0:ℝ)≤(l:ℝ)+1 := by exact_mod_cast nonnegL
  have u1 : (0:ℝ)≤5/11-(u:ℝ) := by
    have z : ((0:ℚ):ℝ)≤((5/11-u:ℚ):ℝ) := Rat.cast_le.2 nonnegU
    norm_num [Rat.cast_sub,Rat.cast_div] at z
    exact sub_nonneg.mpr z
  have left := bound_positives hp₀ hp₁ l1 (add_le_add hx.1 (le_refl (1:ℝ)))
    (by have z := lower_power (by decide : 0<(10:ℕ)) nonnegL a0 a10; push_cast at z; exact z)
    (by have z := lower_power (by decide : 0<(4:ℕ)) nonnegL a0 a4; push_cast at z; exact z)
  have right := bound_positives hp₀ hp₁ u1 (sub_le_sub_left hx.2 _)
    (by have z := lower_power (by decide : 0<(10:ℕ)) nonnegU b0 b10; push_cast at z; exact z)
    (by have z := lower_power (by decide : 0<(4:ℕ)) nonnegU b0 b4; push_cast at z; exact z)
  have z0 : 0≤max |l| |u| := le_trans (abs_nonneg l) (le_max_left _ _)
  have al : |(l:ℝ)|≤((max |l| |u|:ℚ):ℝ) := by exact_mod_cast (le_max_left |l| |u|)
  have au : |(u:ℝ)|≤((max |l| |u|:ℚ):ℝ) := by exact_mod_cast (le_max_right |l| |u|)
  push_cast at al au
  have X := abs_le.mpr ⟨(abs_le.mp al).1.trans hx.1,hx.2.trans (abs_le.mp au).2⟩
  have X1 : |x|≤1 := X.trans (by exact_mod_cast normU)
  have C := (PowerBounds.sound (b:=⟨0,c⟩) (by decide : 0<(10:ℕ))
    ⟨z0,le_rfl,c0,by simpa using pow_nonneg z0 27,c10⟩).2
  have rz : |x|^p≤(c:ℝ) := (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) X1
      (by norm_num : (0:ℝ)≤27/10) hp₀).trans
    ((Real.rpow_le_rpow (abs_nonneg _) X (by norm_num : (0:ℝ)≤27/10)).trans (by norm_num at C; exact C))
  have core : (29/50:ℝ)≤(a+(11/5)*b-(16/5)*c)/2 := by
    have z : ((29/50:ℚ):ℝ)≤(((a+(11/5)*b-(16/5)*c)/2:ℚ):ℝ) := Rat.cast_le.2 endGap
    norm_num [Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_mul] at z ⊢
    exact z
  unfold joint
  rw [abs_of_nonneg (l1.trans (add_le_add hx.1 (le_refl (1:ℝ)))),
    abs_of_nonpos (show x-5/11≤0 by linarith only [hx.2,u1]),show -(x-5/11)=5/11-x by ring]
  norm_num at left right ⊢
  linarith only [left,right,rz,core]

inductive Cover where
  | cell (a b c : ℚ)
  | split (mid : ℚ) (lower upper : Cover)

def Cover.check (lo hi : ℚ) : Cover→Bool
  | .cell a b c => decide (Cell.Valid lo hi a b c)
  | .split mid L R => L.check lo mid && R.check mid hi

theorem Cover.sound {lo hi : ℚ} {tree : Cover} (h : tree.check lo hi=true)
    {x p : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hx : x∈Icc (lo:ℝ) (hi:ℝ)) :
    (29/50:ℝ)≤joint p (5/11) x := by
  induction tree generalizing lo hi with
  | cell a b c => exact Cell.sound (of_decide_eq_true h) hp₀ hp₁ hx
  | split mid L R ihL ihR =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    by_cases lower : x≤(mid:ℝ)
    · exact ihL l ⟨hx.1,lower⟩
    · exact ihR r ⟨le_of_not_ge lower,hx.2⟩

theorem whole {tree : Cover} (h : tree.check (-1) (5/11)=true) {p : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (x : ℝ) : (29/50:ℝ)≤joint p (5/11) x := by
  have r : (11/20:ℝ)≤(5/11:ℝ)^(3/4:ℝ) := by
    have exactPower := lower_power (x:=5/11) (a:=11/20) (n:=3) (d:=4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at exactPower ⊢
    exact exactPower
  have r' := r.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<5/11) (by norm_num)
    (show p-2≤3/4 by linarith only [hp₁]))
  have C : (27/10:ℝ)*(17/10)≤p*(p-1) := mul_le_mul hp₀ (by linarith only [hp₀])
    (by norm_num) (by linarith only [hp₀])
  have C' : (27/10:ℝ)*(17/10)/4≤p*(p-1)/4 := by linarith only [C]
  have exterior : (29/50:ℝ)≤(p*(p-1)/4)*(5/11:ℝ)^(p-2) := by
    exact (by norm_num : (29/50:ℝ)≤(27/10)*(17/10)/4*(11/20)).trans
      (mul_le_mul C' r' (by norm_num) (by linarith only [C']))
  exact of_compact (by linarith only [hp₀]) (by norm_num) (by linarith only [hp₀]) exterior
    (fun b hb ↦ Cover.sound h hp₀ hp₁ (by norm_num at hb ⊢; exact hb)) x


end HlawkaDualTwoLightJointCompact

end

section

open HlawkaDualTwoLightJointPower HlawkaDualTwoLightJointCompact

namespace HlawkaDualTwoLightJointNumeric128

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option exponentiation.threshold 40000

private def trace : Cover :=
  .split (-3/11:ℚ) (.split (-7/11:ℚ) (.split (-9/11:ℚ) (.split (-10/11:ℚ) (.cell (0:ℚ) (23103945398473/10000000000000:ℚ) (10000000000001/10000000000000:ℚ)) (.cell (13682646783/10000000000000:ℚ) (1917721098859/1000000000000:ℚ) (7731072572661/10000000000000:ℚ))) (.split (-8/11:ℚ) (.cell (92045509049/10000000000000:ℚ) (15699535431789/10000000000000:ℚ) (1454234803629/2500000000000:ℚ)) (.cell (2807072091/100000000000:ℚ) (12648211361973/10000000000000:ℚ) (4232361108343/10000000000000:ℚ)))) (.split (-5/11:ℚ) (.split (-6/11:ℚ) (.cell (154801477199/2500000000000:ℚ) (1:ℚ) (1475619760759/5000000000000:ℚ)) (.cell (1143767172831/10000000000000:ℚ) (153886354483/200000000000:ℚ) (973235922319/5000000000000:ℚ))) (.split (-4/11:ℚ) (.split (-9/22:ℚ) (.cell (377673097389/2000000000000:ℚ) (6682054759427/10000000000000:ℚ) (9518066807/80000000000:ℚ)) (.cell (1176662332353/5000000000000:ℚ) (5758866576737/10000000000000:ℚ) (89518652709/1000000000000:ℚ))) (.split (-7/22:ℚ) (.cell (2885291696151/10000000000000:ℚ) (2460606494047/5000000000000:ℚ) (26053238669/400000000000:ℚ)) (.split (-13/44:ℚ) (.cell (872024323247/2500000000000:ℚ) (113333547497/250000000000:ℚ) (45417525617/1000000000000:ℚ)) (.cell (3817242915081/10000000000000:ℚ) (520688029011/1250000000000:ℚ) (371813217821/10000000000000:ℚ))))))) (.split (1/11:ℚ) (.split (-1/11:ℚ) (.split (-2/11:ℚ) (.split (-5/22:ℚ) (.split (-1/4:ℚ) (.cell (520688029011/1250000000000:ℚ) (3817242915081/10000000000000:ℚ) (149774246079/5000000000000:ℚ)) (.split (-21/88:ℚ) (.cell (113333547497/250000000000:ℚ) (3650309577151/10000000000000:ℚ) (118415356759/5000000000000:ℚ)) (.cell (4724744835903/10000000000000:ℚ) (872024323247/2500000000000:ℚ) (208876162983/10000000000000:ℚ)))) (.split (-9/44:ℚ) (.split (-19/88:ℚ) (.cell (2460606494047/5000000000000:ℚ) (1665273948213/5000000000000:ℚ) (45773885841/2500000000000:ℚ)) (.cell (2561401476011/5000000000000:ℚ) (1588801489203/5000000000000:ℚ) (159415853163/10000000000000:ℚ))) (.split (-17/88:ℚ) (.split (-35/176:ℚ) (.cell (5329571115551/10000000000000:ℚ) (1551419439169/5000000000000:ℚ) (137762986467/10000000000000:ℚ)) (.cell (339682161719/625000000000:ℚ) (151460194091/500000000000:ℚ) (6383656663/500000000000:ℚ))) (.split (-3/16:ℚ) (.cell (554157366259/1000000000000:ℚ) (1478345308539/5000000000000:ℚ) (118061656633/10000000000000:ℚ)) (.cell (353097208283/625000000000:ℚ) (2885291696151/10000000000000:ℚ) (108918947133/10000000000000:ℚ)))))) (.split (-3/22:ℚ) (.split (-7/44:ℚ) (.split (-15/88:ℚ) (.split (-31/176:ℚ) (.cell (5758866576737/10000000000000:ℚ) (2814999714717/10000000000000:ℚ) (25058827529/2500000000000:ℚ)) (.cell (1467378590611/2500000000000:ℚ) (1372903625953/5000000000000:ℚ) (18400192473/2000000000000:ℚ))) (.split (-29/176:ℚ) (.cell (5981505644793/10000000000000:ℚ) (2677706870113/10000000000000:ℚ) (84206028483/10000000000000:ℚ)) (.split (-57/352:ℚ) (.cell (6094847366943/10000000000000:ℚ) (1322031940363/5000000000000:ℚ) (38420268497/5000000000000:ℚ)) (.cell (6152026809431/10000000000000:ℚ) (1305345557407/5000000000000:ℚ) (1145557637/156250000000:ℚ))))) (.split (-13/88:ℚ) (.split (-27/176:ℚ) (.split (-5/32:ℚ) (.cell (6209546460177/10000000000000:ℚ) (515517527577/2000000000000:ℚ) (13978883233/2000000000000:ℚ)) (.cell (783425897969/1250000000000:ℚ) (636188128591/2500000000000:ℚ) (6657544381/1000000000000:ℚ))) (.split (-53/352:ℚ) (.cell (3162804921999/5000000000000:ℚ) (2512184807589/10000000000000:ℚ) (63357489479/10000000000000:ℚ)) (.cell (1596038826007/2500000000000:ℚ) (2479883579803/10000000000000:ℚ) (6023926393/1000000000000:ℚ)))) (.split (-25/176:ℚ) (.split (-51/352:ℚ) (.cell (6443044426231/10000000000000:ℚ) (1223923946073/5000000000000:ℚ) (57219470741/10000000000000:ℚ)) (.cell (3251139036139/5000000000000:ℚ) (604019201163/2500000000000:ℚ) (54296806129/10000000000000:ℚ))) (.split (-49/352:ℚ) (.cell (6561857103121/10000000000000:ℚ) (2384569376239/10000000000000:ℚ) (10293991753/2000000000000:ℚ)) (.cell (1324356475799/2000000000000:ℚ) (1176662332353/5000000000000:ℚ) (9747521917/2000000000000:ℚ)))))) (.split (-5/44:ℚ) (.split (-1/8:ℚ) (.split (-23/176:ℚ) (.split (-47/352:ℚ) (.cell (6682054759427/10000000000000:ℚ) (2322341726723/10000000000000:ℚ) (46098431581/10000000000000:ℚ)) (.cell (6742675103231/10000000000000:ℚ) (1145809808913/5000000000000:ℚ) (43551089599/10000000000000:ℚ))) (.split (-45/352:ℚ) (.cell (6803644268519/10000000000000:ℚ) (282644674051/1250000000000:ℚ) (41094240111/10000000000000:ℚ)) (.cell (6864963112697/10000000000000:ℚ) (557738525929/2500000000000:ℚ) (38726530983/10000000000000:ℚ)))) (.split (-21/176:ℚ) (.split (-43/352:ℚ) (.cell (6926632492473/10000000000000:ℚ) (2201008803841/10000000000000:ℚ) (2277912577/625000000000:ℚ)) (.cell (1397730652771/2000000000000:ℚ) (2171320543711/10000000000000:ℚ) (34253080773/10000000000000:ℚ))) (.split (-41/352:ℚ) (.cell (3525513141079/5000000000000:ℚ) (535472093271/2500000000000:ℚ) (32144590143/10000000000000:ℚ)) (.cell (7113752402007/10000000000000:ℚ) (4126389337/19531250000:ℚ) (15059870109/5000000000000:ℚ))))) (.split (-9/88:ℚ) (.split (-19/176:ℚ) (.cell (1435366495467/2000000000000:ℚ) (2055118878121/10000000000000:ℚ) (7044282979/2500000000000:ℚ)) (.cell (3652028953369/5000000000000:ℚ) (999267760641/5000000000000:ℚ) (191664001/78125000000:ℚ))) (.split (-17/176:ℚ) (.cell (3716354694083/5000000000000:ℚ) (1942953615563/10000000000000:ℚ) (4240153279/2000000000000:ℚ)) (.cell (3781396864287/5000000000000:ℚ) (377673097389/2000000000000:ℚ) (145350949/80000000000:ℚ))))))) (.split (0:ℚ) (.split (-1/22:ℚ) (.split (-3/44:ℚ) (.split (-7/88:ℚ) (.split (-15/176:ℚ) (.cell (153886354483/200000000000:ℚ) (917381720803/5000000000000:ℚ) (15425517759/10000000000000:ℚ)) (.cell (978411020051/1250000000000:ℚ) (1782139765661/10000000000000:ℚ) (3239680673/2500000000000:ℚ))) (.cell (3980855906133/5000000000000:ℚ) (1679796564501/10000000000000:ℚ) (10756264999/10000000000000:ℚ))) (.split (-5/88:ℚ) (.cell (329397832399/400000000000:ℚ) (395318440229/2500000000000:ℚ) (3547114157/5000000000000:ℚ)) (.cell (2128518426959/2500000000000:ℚ) (1486508893753/10000000000000:ℚ) (2168132409/5000000000000:ℚ)))) (.split (-1/44:ℚ) (.cell (219978733301/250000000000:ℚ) (654000686977/5000000000000:ℚ) (1186940001/5000000000000:ℚ)) (.cell (9387358257197/10000000000000:ℚ) (1143767172831/10000000000000:ℚ) (182661819/5000000000000:ℚ)))) (.split (1/22:ℚ) (.cell (1:ℚ) (34242425537/400000000000:ℚ) (1186940001/5000000000000:ℚ)) (.cell (2255038259887/2000000000000:ℚ) (154801477199/2500000000000:ℚ) (15425517759/10000000000000:ℚ))))) (.split (3/11:ℚ) (.cell (12648211361973/10000000000000:ℚ) (92045509049/10000000000000:ℚ) (149774246079/5000000000000:ℚ)) (.cell (1917721098859/1000000000000:ℚ) (0:ℚ) (9518066807/80000000000:ℚ))))

theorem joint_lower {p : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (x : ℝ) :
    (29/50:ℝ)≤joint p (5/11) x :=
  whole (show trace.check (-1) (5/11)=true by decide +kernel) hp₀ hp₁ x


end HlawkaDualTwoLightJointNumeric128

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment HlawkaDualTwoLightPositiveCap
open HlawkaDualTwoLightActivation055 (paired_upper coefficient_upper)

namespace HlawkaDualTwoLightJoint128

set_option autoImplicit false

private theorem core_light_cost {p ρ δ η X G V B L J : ℝ}
    (hp : 2<p) (hP : p≤11/4) (hρ : 0<ρ) (hη : |η|<1) (hB : 0<B)
    (hPowerCap : ρ^(p-1)+B≤L) (hPowerSpend : ρ^(p-1)≤(7/100)*L) (hJ : 0≤J)
    (hQuadSpend : p*(p-1)/2≤(93/100)*(p/4)*J*(11/50:ℝ)^(p-2)/ρ)
    (hSmall : (1-2/p)*(p*(p-1)/2)*
      (2*(p*(p-1)/2)/(p*(B*ρ^(1-p))))^(2/(p-2))≤(199/500)*ρ^p)
    (power : L*(1-|η|)^(1-p)*|V|^p≤heavy (divergence p (-G)) η V)
    (quad : (p/4)*J*(1-|η|)*|G|^(p-2)*(V/(1-|η|))^2≤heavy (divergence p (-G)) η V) :
    let ε := 1-|η|
    let R := ρ^(1-p)*heavy (divergence p (-G)) η V
    let P := ε*paired (divergence p X) δ 0 (V/ε)
    P≤R+ε*(199/500)*ρ^p*|X|^p ∧ ((11/50)*ρ*|X|≤|G| → P≤R) := by
  let ε := 1-|η|
  let v := V/ε
  let R := ρ^(1-p)*heavy (divergence p (-G)) η V
  let P := ε*paired (divergence p X) δ 0 v
  let C := p*(p-1)/2
  change P≤R+ε*(199/500)*ρ^p*|X|^p ∧ ((11/50)*ρ*|X|≤|G| → P≤R)
  have C₀ : 0<C := div_pos (mul_pos (by linarith only [hp]) (by linarith only [hp])) (by norm_num)
  have pp : 0≤p := by linarith only [hp]
  have hE : 0<ε := sub_pos.mpr hη
  have exp : 0≤p-2 := by linarith only [hp]
  have rInv : 0<ρ^(1-p) := Real.rpow_pos_of_pos hρ _
  have pX := Real.rpow_nonneg (abs_nonneg X) (p-2)
  have powV := Real.rpow_nonneg (abs_nonneg v) p
  have pairUpper : P≤ε*(C*|X|^(p-2)*v^2+|v|^p) :=
    mul_le_mul_of_nonneg_left (paired_upper hp (by linarith only [hP])) hE.le
  have eV : ε^(1-p)*|V|^p=ε*|v|^p := by
    dsimp [v]
    rw [abs_div,abs_of_pos hE,Real.div_rpow (abs_nonneg _) hE.le,Real.rpow_sub hE,Real.rpow_one]
    ring
  have lightPower : L*ρ^(1-p)*ε*|v|^p≤R := by
    change L*ε^(1-p)*|V|^p≤_ at power
    rw [mul_assoc L,eV] at power
    have scaled := mul_le_mul_of_nonneg_left power rInv.le
    dsimp only [R]
    nlinarith only [scaled]
  have cancel : ρ^(p-1)*ρ^(1-p)=1 := by
    rw [←Real.rpow_add hρ,show (p-1)+(1-p)=0 by ring,Real.rpow_zero]
  constructor
  · have pay : 1+B*ρ^(1-p)≤L*ρ^(1-p) := by
      have bound := mul_le_mul_of_nonneg_right hPowerCap rInv.le
      rwa [add_mul,cancel] at bound
    have cost := mul_le_mul_of_nonneg_right pay (mul_nonneg hE.le powV)
    have maxLoss := scaled_quadratic_minus_power (X:=X) (v:=v) hp C₀ (mul_pos hB rInv)
    have loss := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg (abs_nonneg X) p)
    have err := mul_le_mul_of_nonneg_left (maxLoss.trans loss) hE.le
    nlinarith only [pairUpper,lightPower,cost,err]
  · intro hG
    have qScaled := mul_le_mul_of_nonneg_left quad rInv.le
    change _≤R at qScaled
    have hq := Real.rpow_le_rpow (by positivity : 0≤(11/50:ℝ)*ρ*|X|) hG exp
    rw [Real.mul_rpow (by positivity) (abs_nonneg X),Real.mul_rpow (by norm_num) hρ.le] at hq
    have nonneg : 0≤(93/100)*(p/4)*J*ρ^(1-p) := by positivity
    have pairCoeff := mul_le_mul_of_nonneg_left hq nonneg
    have identity : ((93/100)*(p/4)*J*ρ^(1-p))*
        ((11/50:ℝ)^(p-2)*ρ^(p-2)*|X|^(p-2)) =
      ((93/100)*(p/4)*J*(11/50:ℝ)^(p-2)/ρ)*|X|^(p-2) := by
      have e : ρ^(1-p)*ρ^(p-2)=1/ρ := by
        rw [←Real.rpow_add hρ,show 1-p+(p-2)=(-1:ℝ) by ring,Real.rpow_neg_one,one_div]
      calc
        _ = ((93/100)*(p/4)*J*(11/50:ℝ)^(p-2))*(ρ^(1-p)*ρ^(p-2))*|X|^(p-2) := by ring
        _ = _ := by rw [e]; ring
    rw [identity] at pairCoeff
    have lower := (mul_le_mul_of_nonneg_right hQuadSpend pX).trans pairCoeff
    have spending := mul_le_mul_of_nonneg_right lower (mul_nonneg hE.le (sq_nonneg v))
    have quadratic : C*|X|^(p-2)*(ε*v^2)≤(93/100)*R := by
      have reserve := mul_le_mul_of_nonneg_left qScaled (by norm_num : (0:ℝ)≤93/100)
      change _*( (p/4)*J*ε*|G|^(p-2)*v^2)≤R at qScaled
      change _*(_*( (p/4)*J*ε*|G|^(p-2)*v^2))≤_ at reserve
      dsimp only [C]
      nlinarith only [reserve,spending]
    have hp₀ : 1≤(7/100)*L*ρ^(1-p) := by
      have h := mul_le_mul_of_nonneg_right hPowerSpend rInv.le
      rw [cancel] at h
      linarith only [h]
    have pMoment := mul_le_mul_of_nonneg_right hp₀ (mul_nonneg hE.le powV)
    have powerPaid : ε*|v|^p≤(7/100)*R := by
      have reserve := mul_le_mul_of_nonneg_left lightPower (by norm_num : (0:ℝ)≤7/100)
      nlinarith only [pMoment,reserve]
    nlinarith only [pairUpper,quadratic,powerPaid]

private theorem light_coeff {p ρ a J : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hR : ρ≤a)
    (hJ : 0≤J)
    (hBound : (77/32)*a≤(93/100)*(27/40)*J*(8/25)) :
    p*(p-1)/2 ≤ (93/100)*(p/4)*J*(11/50:ℝ)^(p-2)/ρ := by
  have pa : 0≤p/4 := by linarith only [hp₀]
  have coef : (93/100)*(27/40)*J≤(93/100)*(p/4)*J := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hp₀]) (by norm_num)) hJ
  have total := mul_le_mul coef (total_cutoff_large hp₁) (by norm_num : (0:ℝ)≤8/25) (by positivity)
  have h := (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ)≤77/32)).trans (hBound.trans total)
  exact (coefficient_upper (by linarith only [hp₀]) hp₁).trans ((le_div_iff₀ hρ).2 h)

theorem light_cost {p ρ δ η X G V : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ : 0<ρ) (hρU : ρ≤16/109) (hη : |η|<1)
    (hRatio : (5/11:ℝ)≤(1-|η|)/(1+|η|)) :
    let ε := 1-|η|
    let R := ρ^(1-p)*heavy (divergence p (-G)) η V
    let P := ε*paired (divergence p X) δ 0 (V/ε)
    P≤R+ε*(199/500)*ρ^p*|X|^p ∧ ((11/50)*ρ*|X|≤|G| → P≤R) := by
  have hp : 2<p := by linarith only [hp₀]
  have power := HlawkaDualTwoLightJointPower.heavy_power (b:=-G) (V:=V) hp (by norm_num)
    hη hRatio (HlawkaDualTwoLightJointNumeric128.joint_lower hp₀ hp₁)
  have quad := HlawkaDualTwoLightJointPower.heavy_quadratic (b:=-G) (V:=V) (J:=39/22) hp hη hRatio
    (by linarith only [hp₀])
  dsimp only at quad
  rw [abs_neg] at quad
  have rPow := (rho_bounds hp₀ hρ hρU).2
  exact core_light_cost (B:=541/1000) (L:=29/50) (J:=39/22) hp hp₁ hρ hη (by norm_num)
    (by linarith only [rPow]) (by linarith only [rPow]) (by norm_num)
    (light_coeff hp₀ hp₁ hρ hρU (by norm_num) (by norm_num))
    (small_light_loss hp₀ hp₁ hρ hρU) power quad


end HlawkaDualTwoLightJoint128

end

section

open HlawkaDualTwoLightReserve

namespace HlawkaDualTwoLightJoint128

set_option autoImplicit false

theorem budget_reserve {r ρ ε θ : ℝ} (hr : 1≤r) (hρ : 0<ρ) (hρU : ρ≤16/109)
    (hPower : ρ^r≤39/1000) (hε : 0≤ε) (hεU : ε≤1) (hθ : 0≤θ) (hθU : θ≤1) :
    let lam := (57/100:ℝ)*ε*θ
    let a := lam*ρ^r
    let y := ρ*(1-(1+a)^(-1/r))
    (1-(13/250)*θ)*(lam*ρ^(r+1))≤1-(1+y)^(-r) := by
  let lam := (57/100:ℝ)*ε*θ
  let a := lam*ρ^r
  let y := ρ*(1-(1+a)^(-1/r))
  change (1-(13/250)*θ)*(lam*ρ^(r+1))≤1-(1+y)^(-r)
  have hrp : 0<r := zero_lt_one.trans_le hr
  have invr : 0≤1/r := by positivity
  have invrU : 1/r≤1 := (div_le_iff₀ hrp).2 (by linarith only [hr])
  have lam₀ : 0≤lam := by dsimp [lam]; positivity
  have lamU : lam≤(57/100)*θ := by dsimp [lam]; nlinarith only [mul_nonneg (sub_nonneg.mpr hεU) hθ]
  have a₀ : 0≤a := mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _)
  have aU : a≤(57/100)*θ*(39/1000) := by
    have h := mul_le_mul lamU hPower (Real.rpow_nonneg hρ.le _) (by positivity : 0≤(57/100:ℝ)*θ)
    dsimp only [a]
    nlinarith only [h]
  have y₀ : 0≤y := by
    dsimp [y]
    apply mul_nonneg hρ.le
    apply sub_nonneg.mpr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [a₀])
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hrp.le)
  have bracket := one_sub_negative_power_bracket invr a₀
  rw [show -(1/r)=-1/r by ring] at bracket
  have ryU : r*y≤ρ*a := by
    have h := mul_le_mul_of_nonneg_left bracket.2 (mul_nonneg hrp.le hρ.le)
    have eq : (r*ρ)*(1/r*a)=ρ*a := by field_simp [hrp.ne'] <;> ring
    rw [eq] at h
    dsimp [y]
    nlinarith only [h]
  have ry₀ : 0≤r*y := mul_nonneg hrp.le y₀
  have loss : 2*a+2*(r*y)≤(13/250)*θ := by
    have h := mul_le_mul hρU aU a₀ (by norm_num : (0:ℝ)≤16/109)
    nlinarith only [h,ryU,aU,hθ]
  have factor₀ : 0≤1-2*(r*y) := by linarith only [loss,a₀,hθU]
  have aLower : (1/r)*a*(1-2*a)≤1-(1+a)^(-1/r) := by
    have h := mul_le_mul_of_nonneg_right (show 1/r+1≤2 by linarith only [invrU]) a₀
    exact (mul_le_mul_of_nonneg_left (show 1-2*a≤1-(1/r+1)*a by linarith only [h])
      (mul_nonneg invr a₀)).trans bracket.1
  have bind : ρ*a=lam*ρ^(r+1) := by dsimp only [a]; rw [Real.rpow_add hρ,Real.rpow_one]; ring
  have ryLower : lam*ρ^(r+1)*(1-2*a)≤r*y := by
    have h := mul_le_mul_of_nonneg_left aLower (mul_nonneg hrp.le hρ.le)
    have eq : (r*ρ)*(1/r*a*(1-2*a))=(ρ*a)*(1-2*a) := by field_simp [hrp.ne'] <;> ring
    rw [eq,bind] at h
    dsimp [y]
    nlinarith only [h]
  have lower := (one_sub_negative_power_bracket hrp.le y₀).1
  have ryBound : r*y*(1-2*(r*y))≤1-(1+y)^(-r) := by
    have h := mul_le_mul_of_nonneg_right (show r+1≤2*r by linarith only [hr]) y₀
    exact (mul_le_mul_of_nonneg_left (by linarith only [h]) ry₀).trans lower
  have multiplier : 1-(13/250)*θ≤(1-2*a)*(1-2*(r*y)) := by
    nlinarith only [loss,mul_nonneg a₀ ry₀]
  calc
    _ ≤ ((1-2*a)*(1-2*(r*y)))*(lam*ρ^(r+1)) :=
      mul_le_mul_of_nonneg_right multiplier (mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _))
    _ = (lam*ρ^(r+1)*(1-2*a))*(1-2*(r*y)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ryLower factor₀).trans ryBound

theorem small_total_reserve {p ρ θ ε δ X G H reserve : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hρ : 0<ρ) (hρU : ρ≤16/109)
    (hθ : 0≤θ) (hθU : θ≤1) (hε : 0≤ε) (hδ : |δ|=(1-θ)*ρ)
    (hH : (p/2)*|X|^(p-2)*(G-δ*X)^2≤H)
    (hReserve : (1-(13/250)*θ)*((57/100)*ε*θ*ρ^p)≤reserve)
    (hG : |G|<(11/50)*ρ*|X|) :
    (57/100)*ε*θ*|G|^p+ε*(199/500)*ρ^p*|X|^p≤ε*H+reserve*|X|^p := by
  let U := G-δ*X
  let u := |U|/(ρ*|X|)
  let D := ρ^p*|X|^p
  let m := (57/100:ℝ)*(1-13/250-17/1000)
  have hp : 2<p := by linarith only [hp₀]
  have hX : 0 < |X| := lt_of_le_of_ne (abs_nonneg _) (by
    intro hz
    have hz' : |X|=0 := hz.symm
    rw [hz',mul_zero] at hG
    exact (abs_nonneg G).not_gt hG)
  have hDen : 0<ρ*|X| := mul_pos hρ hX
  have hXp : 0≤|X|^p := Real.rpow_nonneg hX.le _
  have hD : 0≤D := mul_nonneg (Real.rpow_nonneg hρ.le _) hXp
  have hGap : 1-11/50-θ≤u := by
    have triangle := abs_add_le G (-U)
    rw [show G+ -U=δ*X by dsimp [U]; ring,abs_neg,abs_mul,hδ] at triangle
    exact (le_div_iff₀ hDen).2 (by nlinarith only [triangle,hG])
  have hU : U^2=u^2*(ρ*|X|)^2 := by
    rw [← sq_abs U]
    dsimp [u]
    field_simp [hDen.ne']
  have combineX : |X|^(p-2)*|X|^2=|X|^p := by
    rw [← Real.rpow_two,← Real.rpow_add hX,show p-2+2=p by ring]
  have combineR : ρ^(p-2)*ρ^2=ρ^p := by
    rw [← Real.rpow_two,← Real.rpow_add hρ,show p-2+2=p by ring]
  have hρB := (rho_bounds hp₀ hρ hρU).1
  have hScale : 5*ρ^p≤(p/2)*ρ^2 := by
    have h := mul_le_mul_of_nonneg_right (show 5*ρ^(p-2)≤p/2 by linarith only [hρB,hp₀]) (sq_nonneg ρ)
    nlinarith only [h,congrArg (fun z : ℝ ↦ 5*z) combineR]
  have hHeavy : 5*u^2*D≤H := by
    have h := mul_le_mul_of_nonneg_right hScale (mul_nonneg (sq_nonneg u) hXp)
    calc
      _ ≤ (p/2)*ρ^2*(u^2*|X|^p) := by dsimp [D]; nlinarith only [h]
      _ = (p/2)*|X|^(p-2)*U^2 := by rw [hU,← combineX]; ring
      _ ≤ H := hH
  have small : |G|^p≤(17/1000)*D := by
    have h := Real.rpow_le_rpow (abs_nonneg G) hG.le (show 0≤p by linarith only [hp])
    rw [Real.mul_rpow (by positivity) hX.le,Real.mul_rpow (by norm_num) hρ.le] at h
    have z := mul_le_mul_of_nonneg_right (total_cutoff_small hp₀) hD
    dsimp [D] at z ⊢
    nlinarith only [h,z]
  have m₀ : 0≤m := by norm_num [m]
  have range := mul_le_mul_of_nonneg_left hGap m₀
  have reserve_bound : (199/500:ℝ)≤5*u^2+m*θ := by
    have numerical : (199/500:ℝ)≤m*(1-11/50)-m^2/20 := by norm_num [m]
    nlinarith only [range,numerical,sq_nonneg (u-m/10)]
  have pay := mul_le_mul_of_nonneg_right reserve_bound (mul_nonneg hε hD)
  have hHeavy' := mul_le_mul_of_nonneg_left hHeavy hε
  have hG' := mul_le_mul_of_nonneg_left small (show 0≤(57/100:ℝ)*ε*θ by positivity)
  have hBudget : (237/250)*((57/100)*ε*θ*ρ^p)*|X|^p≤reserve*|X|^p := by
    have coeff : (237/250:ℝ)≤1-(13/250)*θ := by linarith only [hθU]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right coeff (by positivity)).trans hReserve) hXp
  dsimp only [D,m] at pay hHeavy' hG'
  nlinarith only [pay,hHeavy',hG',hBudget]


end HlawkaDualTwoLightJoint128

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualTwoLightActivation055 (heavy_bounds)
open HlawkaDualTwoLightActivation068 (heavy_power)

namespace HlawkaDualTwoLightJoint128

set_option autoImplicit false

noncomputable def first_coefficient (p W s δ η : ℝ) : ℝ :=
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  s*(1+(57/100)*ε*θ*ρ^(p-1))^(-1/(p-1))

private theorem first_coefficient_bounds {p W s δ η : ℝ} (hp : 2<p) (hW : 0<W) (hs : 0<s)
    (hδ : |δ|≤s/W) (hη : |η|<1) :
    0<first_coefficient p W s δ η ∧ first_coefficient p W s δ η≤s := by
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  let A := (57/100:ℝ)*ε*θ*ρ^(p-1)
  have hρ : 0<ρ := div_pos hs hW
  have hE : 0<ε := sub_pos.mpr hη
  have hθ : 0≤θ := sub_nonneg.mpr ((div_le_iff₀ hρ).2 (by simpa using hδ))
  have hA : 0≤A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) hθ) (Real.rpow_nonneg hρ.le _)
  have hT : 0<1+A := by linarith
  have r : 0<p-1 := by linarith
  have exp : -(1:ℝ)/(p-1)≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) r.le
  change 0<s*(1+A)^(-1/(p-1)) ∧ s*(1+A)^(-1/(p-1))≤s
  exact ⟨mul_pos hs (Real.rpow_pos_of_pos hT _),
    mul_le_of_le_one_right hs.le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hA]) exp)⟩

private theorem activation_comparison {p W s δ η X G Y : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hW : 0<W) (hs : 0<s) (hm : W+s=1)
    (hρM : s/W≤16/109) (hθM : (15/32:ℝ)≤1-|δ|/(s/W)) (hδ : |δ|≤s/W) (hη : |η|<1)
    (hPair : (5/11:ℝ)≤(1-|η|)/(1+|η|)) :
    let a := first_coefficient p W s δ η
    a^(1-p)*|G|^p+(1-a)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X))≤
      W^(1-p)*(|X|^p+heavy (divergence p X) δ (G-δ*X))+
      s^(1-p)*(|G|^p+heavy (divergence p (-G)) η (Y+η*G)) := by
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  let lam := (57/100:ℝ)*ε*θ
  let A := lam*ρ^(p-1)
  let a := first_coefficient p W s δ η
  let L := (1-a)/W
  let U := G-δ*X
  let V := Y+η*G
  let T := paired (divergence p X) δ η (Y+η*δ*X)
  let H := heavy (divergence p X) δ U
  let R := heavy (divergence p (-G)) η V
  let P := ε*paired (divergence p X) δ 0 (V/ε)
  have hp : 2<p := by linarith
  have hr : 0<p-1 := by linarith
  have hρ : 0<ρ := div_pos hs hW
  have hE : 0<ε := sub_pos.mpr hη
  have hE₁ : ε≤1 := by dsimp [ε]; linarith only [abs_nonneg η]
  have hθ : 0≤θ := sub_nonneg.mpr ((div_le_iff₀ hρ).2 (by simpa using hδ))
  have hθ₁ : θ≤1 := by
    dsimp [θ]
    linarith only [div_nonneg (abs_nonneg δ) hρ.le]
  have hDecomp : |δ|=(1-θ)*ρ := by dsimp [θ]; field_simp [hρ.ne'] <;> ring
  have hA : 0≤A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) hθ) (Real.rpow_nonneg hρ.le _)
  have Aa : a=s*(1+A)^(-1/(p-1)) := rfl
  obtain ⟨ha,haU⟩ := first_coefficient_bounds hp hW hs hδ hη
  have hsA : 0<1-a := by linarith only [hm,hW,haU]
  have hL₁ : 1≤L := (le_div_iff₀ hW).2 (by linarith only [hm,haU])
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have Lform : L=1+ρ*(1-(1+A)^(-1/(p-1))) := by
    dsimp only [L,ρ]
    rw [Aa]
    field_simp [hW.ne']
    nlinarith only [hm]
  have hδ₁ : |δ|<1 := hδ.trans_lt (hρM.trans_lt (by norm_num))
  have hHeavy := heavy_bounds (b:=X) (δ:=δ) (u:=U) hp hδ₁
  have hPower := heavy_power (b:=X) (δ:=δ) (u:=U) hp₀ hp₁ hδ₁
  have hLight := light_cost (δ := δ) (η := η) (X := X) (G := G) (V := V) hp₀ hp₁ hρ hρM hη hPair
  have hRes : (1-(13/250)*θ)*(lam*ρ^p)≤1-L^(1-p) := by
    have h := budget_reserve (r := p-1) (by linarith) hρ hρM (rho_bounds hp₀ hρ hρM).2
      hE.le hE₁ hθ hθ₁
    change (1-(13/250)*θ)*(lam*ρ^(p-1+1))≤1-(1+ρ*(1-(1+A)^(-1/(p-1))))^(-(p-1)) at h
    rw [show p-1+1=p by ring,show -(p-1)=1-p by ring,← Lform] at h
    exact h
  have paid : lam*|G|^p+P≤ε*H+ρ^(1-p)*R+(1-L^(1-p))*|X|^p := by
    by_cases hG : (11/50)*ρ*|X|≤|G|
    · have heavyCost := heavy_comparison hp₀ hp₁ hρ hρM hθ hθ₁ hθM hDecomp hHeavy.1 hPower
      rw [show δ*X+U=G by dsimp [U]; ring] at heavyCost
      have cost := mul_le_mul_of_nonneg_left heavyCost hE.le
      have reserve := mul_le_mul_of_nonneg_right hRes (Real.rpow_nonneg (abs_nonneg X) p)
      have light := hLight.2 hG
      change P≤ρ^(1-p)*R at light
      dsimp only [lam] at reserve ⊢
      nlinarith only [cost,reserve,light]
    · have heavyCost := small_total_reserve hp₀ hρ hρM hθ hθ₁ hE.le hDecomp hHeavy.1 hRes
        (lt_of_not_ge hG)
      have light := hLight.1
      change P≤ρ^(1-p)*R+ε*(199/500)*ρ^p*|X|^p at light
      dsimp only [lam]
      nlinarith only [heavyCost,light]
  have hPR := paired_perturb (δ := δ) (η := η) (u := U) (v := V)
    (divergence_convex (g := X) hp) hδ₁ hη
  rw [show V-η*U=Y+η*δ*X by dsimp [V,U]; ring] at hPR
  change T≤ |η| * H+P at hPR
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ₁
  have hT : 0≤T := heavy_nonneg hp hPair
  have c : L^(1-p)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by linarith)
  have hScaled := mul_le_of_le_one_left hT c
  have hEH : ε*H+|η| * H=H := by dsimp [ε]; ring
  have normalized : lam*|G|^p+L^(1-p)*(|X|^p+T)≤|X|^p+H+ρ^(1-p)*R := by
    nlinarith only [hPR,hScaled,paid,hEH]
  have coefL : W^(1-p)*L^(1-p)=(1-a)^(1-p) := by
    rw [← Real.mul_rpow hW.le hL.le,show W*L=1-a by dsimp [L]; field_simp [hW.ne']]
  have coefR : W^(1-p)*ρ^(1-p)=s^(1-p) := by
    rw [← Real.mul_rpow hW.le hρ.le,show W*ρ=s by dsimp [ρ]; field_simp [hW.ne']]
  have coefA : a^(1-p)=s^(1-p)+lam*W^(1-p) := by
    have aBase : 0<1+A := by linarith
    rw [Aa,Real.mul_rpow hs.le (Real.rpow_nonneg aBase.le _),← Real.rpow_mul aBase.le,
      show (-1/(p-1))*(1-p)=1 by field_simp [hr.ne'] <;> ring,Real.rpow_one]
    have aρ : s^(1-p)*ρ^(p-1)=W^(1-p) := by
      dsimp [ρ]
      rw [Real.div_rpow hs.le hW.le,show 1-p=-(p-1) by ring,Real.rpow_neg hs.le,Real.rpow_neg hW.le]
      field_simp [(Real.rpow_pos_of_pos hs (p-1)).ne',(Real.rpow_pos_of_pos hW (p-1)).ne']
    have hAρ := congrArg (fun x : ℝ ↦ lam*x) aρ
    dsimp only [A]
    nlinarith only [hAρ]
  have h := mul_le_mul_of_nonneg_left normalized (Real.rpow_nonneg hW.le (1-p))
  change a^(1-p)*|G|^p+(1-a)^(1-p)*(|X|^p+T)≤W^(1-p)*(|X|^p+H)+s^(1-p)*(|G|^p+R)
  rw [coefA,← coefL,← coefR]
  nlinarith only [h]

def Eligible (a b : ℝ) : Prop :=
  a+b≤16/125 ∧ (1/25:ℝ)≤a ∧ (1/25:ℝ)≤b

private theorem ratio_of_pair {u v r : ℝ} (hu : 0<u) (hv : 0<v)
    (h₁ : r*u≤v) (h₂ : r*v≤u) :
    let η := (u-v)/(u+v)
    r≤(1-|η|)/(1+|η|) := by
  let s := u+v
  let η := (u-v)/s
  have hs : 0<s := add_pos hu hv
  have plus : 1+η=2*u/s := by dsimp [η,s]; field_simp [show u+v≠0 by positivity] <;> ring
  have minus : 1-η=2*v/s := by dsimp [η,s]; field_simp [show u+v≠0 by positivity] <;> ring
  change r≤(1-|η|)/(1+|η|)
  rcases le_or_gt 0 η with t|t
  · rw [abs_of_nonneg t,plus,minus]
    have form : (2*v/s)/(2*u/s)=v/u := by field_simp [hs.ne',hu.ne']
    rw [form]
    exact (le_div_iff₀ hu).2 h₁
  · rw [abs_of_neg t,show 1-(-η)=1+η by ring,show 1+(-η)=1-η by ring,plus,minus]
    have form : (2*u/s)/(2*v/s)=u/v := by field_simp [hs.ne',hv.ne']
    rw [form]
    exact (le_div_iff₀ hv).2 h₂

theorem cap_one_moment_budget {p w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hHeavy₀ : w₀≤47/100) (hHeavy₁ : w₁≤47/100) (hWsum : w₀+w₁+w₂+w₃=1)
    (hPair : Eligible w₂ w₃) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1 ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  let s := w₂+w₃
  let W := w₀+w₁
  let δ := (w₀-w₁)/W
  let η := (w₂-w₃)/s
  let a₁ := first_coefficient p W s δ η
  let a₂ := (1-a₁)*((1-η*δ)/2)
  let a₃ := (1-a₁)*((1+η*δ)/2)
  have hp : 2<p := by linarith
  have hs : 0<s := add_pos hw₂ hw₃
  have hW : 0<W := add_pos hw₀ hw₁
  have hsum : W+s=1 := by dsimp [W,s]; linarith only [hWsum]
  have hS : s≤16/125 := hPair.1
  have hρ : s/W≤16/109 := (div_le_iff₀ hW).2 (by linarith only [hS,hsum])
  have hδStrong : |δ|≤(17/32)*(s/W) := by
    dsimp [δ]
    rw [abs_div,abs_of_pos hW,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hW.le
    rw [abs_le]
    dsimp [s] at hS ⊢
    exact ⟨by linarith only [hHeavy₁,hWsum,hS],by linarith only [hHeavy₀,hWsum,hS]⟩
  have hδ : |δ|≤s/W := hδStrong.trans (mul_le_of_le_one_left (div_nonneg hs.le hW.le) (by norm_num))
  have hθ : (15/32:ℝ)≤1-|δ|/(s/W) := by
    have h := (div_le_iff₀ (div_pos hs hW)).2 hδStrong
    linarith only [h]
  have region : (5/11:ℝ)≤(1-|η|)/(1+|η|) := by
    rcases hPair with ⟨hs',tail₂,tail₃⟩
    exact ratio_of_pair hw₂ hw₃ (by linarith only [hs',tail₃]) (by linarith only [hs',tail₂])
  have hδ₁ : |δ|<1 := hδ.trans_lt (hρ.trans_lt (by norm_num))
  have hη : |η|<1 := by
    dsimp [η]
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,one_mul,abs_lt]
    dsimp [s]
    exact ⟨by linarith only [hw₂],by linarith only [hw₃]⟩
  obtain ⟨ha₁,ha₁U⟩ := first_coefficient_bounds hp hW hs hδ hη
  have hA : 0<1-a₁ := by linarith only [ha₁U,hsum,hW]
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ₁
  have hA₂ : 0<a₂ := mul_pos hA (by
    have h := (abs_lt.mp hPair).1
    exact div_pos (show 0<1-η*δ by nlinarith only [h]) (by norm_num))
  have hA₃ : 0<a₃ := mul_pos hA (by
    have h := (abs_lt.mp hPair).2
    exact div_pos (show 0<1+η*δ by nlinarith only [h]) (by norm_num))
  have hSumA : a₁+a₂+a₃=1 := by dsimp only [a₂,a₃]; ring
  refine ⟨a₁,a₂,a₃,ha₁,hA₂,hA₃,hSumA,?_⟩
  intro f₀ f₁ f₂ f₃ hSum
  let X := f₀-f₁
  let G := f₀+f₁
  let Y := f₂-f₃
  have rows₀ := power_pair_identity (g := X) (d := G) (p := p) hW hδ₁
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
  have pairs := power_pair_identity (g := X) (d := Y) (p := p) hA hPair
  have pairEq : a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p=
      (1-a₁)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X)) := by
    rw [show (X+Y)/2=f₀+f₂ by dsimp [X,Y]; linarith only [hSum],
      show (X-Y)/2=f₀+f₃ by dsimp [X,Y]; linarith only [hSum],
      show Y-(-η*δ)*X=Y+η*δ*X by ring] at pairs
    simpa only [a₂,a₃,paired,neg_mul,← sub_eq_add_neg,sub_neg_eq_add] using pairs
  have h := activation_comparison (δ := δ) (η := η) (X := X) (G := G) (Y := Y)
    hp₀ hp₁ hW hs hsum hρ hθ hδ hη region
  change a₁^(1-p)*|G|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤_
  nlinarith only [h,rows₀,rows₁,pairEq]


end HlawkaDualTwoLightJoint128

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaDualTwoLightJoint128 HlawkaDualTwoLightScalar

namespace HlawkaDualTwoLightJoint128

set_option autoImplicit false

theorem two_light_any_pair {p : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHead : ∀ i,w i≤47/100)
    (hTail : Eligible (w 2) (w 3) ∨ Eligible (w 1) (w 3) ∨ Eligible (w 2) (w 1)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp : 1<p := by linarith only [hp₀]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp])).2 (by ring_nf; linarith only)
  have hK := one_le_cyclicConstant hp
  have hJ := HlawkaDualInterpolation.light_cap_lower hq hK (hw 0).le ((hHead 0).trans (by norm_num))
  have hInv : 1/cyclicConstant p≤1 := by
    exact (div_le_iff₀ (zero_lt_one.trans_le hK)).2 (by simpa only [one_mul] using hK)
  have nonneg := mul_nonneg (zero_le_one.trans hq)
    (mul_nonneg (show 0≤1-2*w 0 by linarith only [hHead 0]) (sub_nonneg.mpr hInv))
  have hCap : 1≤w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1)) :=
    (by linarith only [nonneg] : 1≤1+p/(p-1)*((1-2*w 0)*(1-1/cyclicConstant p))).trans hJ
  have hsum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using hMass
  apply scalar_budget_of_four hp w hw
  rcases hTail with h | h | h
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 1) (hw 2) (hw 3)
      (hHead 0) (hHead 1) hsum h
    exact ⟨a,b,c,ha,hb,hc,hA.le.trans hCap,hF⟩
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 2) (hw 1) (hw 3)
      (hHead 0) (hHead 2) (by linarith only [hsum]) h
    refine ⟨b,a,c,hb,ha,hc,by linarith only [hA,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₂ f₁ f₃ (by linarith only [hf])
    linarith only [h]
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 3) (hw 2) (hw 1)
      (hHead 0) (hHead 3) (by linarith only [hsum]) h
    refine ⟨c,b,a,hc,hb,ha,by linarith only [hA,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₃ f₂ f₁ (by linarith only [hf])
    linarith only [h]

theorem two_light_any_pair_from_threshold {p : ℝ} (hp₀ : Real.log 3/Real.log (3/2)≤p) (hp₁ : p≤11/4)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHead : w 0≤47/100)
    (hLight : ∀ i,i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0)
    (hTail : Eligible (w 2) (w 3) ∨ Eligible (w 1) (w 3) ∨ Eligible (w 2) (w 1)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp₂ := HlawkaDualTwoLightActivationScalar.activation_lower.trans hp₀
  have hp : 1<p := by linarith only [hp₂]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp])).2 (by ring_nf; linarith only)
  have hK := one_le_cyclicConstant hp
  have hFactor := Real.rpow_le_one_of_one_le_of_nonpos
    (show 1≤2*cyclicConstant p-1 by linarith only [hK]) (show 1-p/(p-1)≤0 by linarith only [hq])
  refine two_light_any_pair hp₂ hp₁ w hw hMass (fun i ↦ ?_) hTail
  by_cases h : i=0
  · simpa only [h] using hHead
  exact (hLight i h).trans ((mul_le_of_le_one_left (hw 0).le hFactor).trans hHead)


end HlawkaDualTwoLightJoint128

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
        (p≤(11/4:ℝ) ∧ ((w 2+w 3≤17/250 ∨ w 1+w 3≤17/250 ∨ w 2+w 1≤17/250) ∨
            (w 0≤47/100 ∧ (((w 2+w 3≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 2+w 3≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 1+w 3≤2/25 ∧ (1/50:ℝ)≤w 1 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 1+w 3≤16/125 ∧ (1/25:ℝ)≤w 1 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 2+w 1≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 1) ∨
                  (w 2+w 1≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 1)))))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp _ w hw mass half hLight _ q K cap _ hCapW _ _ _ _ _ cut
  obtain ⟨hpU,small⟩ := cut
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
  rcases small with h|⟨head, h⟩
  · exact HlawkaDualTwoLightActivation068.two_light_any_pair_from_threshold hp hpU w weights mass half.le hLight h
  · rcases h with h23|h13|h21
    · rcases h23 with h|h
      · exact HlawkaDualTwoLightActivationBalanced.two_light_any_pair_from_threshold hp hpU w weights mass head hLight (Or.inl (Or.inl h))
      · exact HlawkaDualTwoLightJoint128.two_light_any_pair_from_threshold hp hpU w weights mass head hLight (Or.inl h)
    · rcases h13 with h|h
      · exact HlawkaDualTwoLightActivationBalanced.two_light_any_pair_from_threshold hp hpU w weights mass head hLight (Or.inr (Or.inl (Or.inl h)))
      · exact HlawkaDualTwoLightJoint128.two_light_any_pair_from_threshold hp hpU w weights mass head hLight (Or.inr (Or.inl h))
    · rcases h21 with h|h
      · exact HlawkaDualTwoLightActivationBalanced.two_light_any_pair_from_threshold hp hpU w weights mass head hLight (Or.inr (Or.inr (Or.inl h)))
      · exact HlawkaDualTwoLightJoint128.two_light_any_pair_from_threshold hp hpU w weights mass head hLight (Or.inr (Or.inr h))

#print axioms solution
