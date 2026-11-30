-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_012_region_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:18:48.463022+00:00
-- url     : https://prove2.me/submissions/e42b8e74-d334-49ee-b0fb-8ad80afbe33f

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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum

set_option Elab.async false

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

private theorem mixed_bound {r u v upper lower : ℝ} (hr : 1≤r)
    (hu : (1/2:ℝ)≤u) (hv : 0≤v) (hSmall : v≤1-u)
    (hm : 0≤lower) (hLU : lower≤upper) :
    upper*(u-v)^r-lower*(1-u-v)^r ≤ upper*u^r-lower*(1-u)^r := by
  have h := translated_power_difference (r:=r) (c:=2*u-1) (x:=1-u-v) (y:=1-u)
    hr (by linarith) (by linarith) (by linarith)
  have h₁ : 2*u-1+(1-u-v)=u-v := by ring
  have h₂ : 2*u-1+(1-u)=u := by ring
  rw [h₁,h₂] at h
  have hp := Real.rpow_le_rpow (show 0≤u-v by linarith) (sub_le_self u hv)
    (zero_le_one.trans hr)
  nlinarith only [mul_le_mul_of_nonneg_left h hm,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hLU)]

/-- Bounds the two non-diagonal terms in the derivative as the first
coordinate moves toward the upper edge of a 2+2 sign square. -/
theorem inward_power_bound {r u v b c upper lower : ℝ} (hr : 1≤r)
    (hu : (1/2:ℝ)≤u) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c)
    (hbU : b≤upper) (hcU : c≤upper) :
    b*signedPower r (u-v)+c*signedPower r (u+v-1) ≤ upper*u^r-lower*(1-u)^r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hU : 0≤upper := hL.trans (hbL.trans hbU)
  by_cases hlo : v≤1-u
  · have hpos : 0≤u-v := by linarith
    have hneg : u+v-1≤0 := by linarith
    rw [signedPower,if_pos hpos,signedPower_of_nonpos hr₀ hneg]
    have heq : -(u+v-1)=1-u-v := by ring
    rw [heq]
    have H₁ := mul_le_mul_of_nonneg_right hbU (Real.rpow_nonneg hpos r)
    have H₂ := mul_le_mul_of_nonneg_right hcL (Real.rpow_nonneg (sub_nonneg.mpr hlo) r)
    linarith only [H₁,H₂,mixed_bound hr hu hv hlo hL (hbL.trans hbU)]
  by_cases hhi : u≤v
  · have hpos : 0≤u+v-1 := by linarith
    have hneg : u-v≤0 := by linarith
    rw [signedPower_of_nonpos hr₀ hneg,signedPower,if_pos hpos]
    have heq : -(u-v)=1-u-(1-v) := by ring
    have heq' : u+v-1=u-(1-v) := by ring
    rw [heq,heq']
    have H₁ := mul_le_mul_of_nonneg_right hcU (Real.rpow_nonneg (heq' ▸ hpos) r)
    have H₂ := mul_le_mul_of_nonneg_right hbL
      (Real.rpow_nonneg (show 0≤1-u-(1-v) by linarith) r)
    have H := mixed_bound hr hu (sub_nonneg.mpr hv₁) (show 1-v≤1-u by linarith) hL (hbL.trans hbU)
    linarith only [H₁,H₂,H]
  · have h₁ : 0≤u-v := by linarith
    have h₂ : 0≤u+v-1 := by linarith
    simp only [signedPower,if_pos h₁,if_pos h₂]
    have heq : (u-v)+(u+v-1)=2*u-1 := by ring
    have hA := power_superadditive hr h₁ h₂
    rw [heq] at hA
    have hB := power_superadditive (r:=r) (x:=2*u-1) (y:=1-u) hr (by linarith) (by linarith)
    rw [show (2*u-1)+(1-u)=u by ring] at hB
    have H₁ := mul_le_mul_of_nonneg_right hbU (Real.rpow_nonneg h₁ r)
    have H₂ := mul_le_mul_of_nonneg_right hcU (Real.rpow_nonneg h₂ r)
    have H₃ := mul_le_mul_of_nonneg_right (hbL.trans hbU)
      (Real.rpow_nonneg (sub_nonneg.mpr hu₁) r)
    nlinarith only [H₁,H₂,H₃,mul_le_mul_of_nonneg_left hA hU,mul_le_mul_of_nonneg_left hB hU]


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

noncomputable def sectionDefect (p da db b c u v : ℝ) : ℝ :=
  da*|u|^p+db*|1-u|^p-b*|u-v|^p-c*|u+v-1|^p

private theorem section_derivative (p da db b c u v : ℝ) (hp : 2 < p) :
    HasDerivAt (fun t ↦ sectionDefect p da db b c t v)
      (p*(da*signedPower (p-1) u-db*signedPower (p-1) (1-u)
        -b*signedPower (p-1) (u-v)-c*signedPower (p-1) (u+v-1))) u := by
  have h₁ := abs_power_derivative u hp
  have h₂ := (abs_power_derivative (1-u) hp).comp u ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u))
  have h₃ := (abs_power_derivative (u-v) hp).comp u ((hasDerivAt_id u).sub (hasDerivAt_const u v))
  have h₄ := (abs_power_derivative (u+v-1) hp).comp u
    (((hasDerivAt_id u).add (hasDerivAt_const u v)).sub (hasDerivAt_const u (1:ℝ)))
  convert (((h₁.const_mul da).add (h₂.const_mul db)).sub (h₃.const_mul b)).sub (h₄.const_mul c) using 1 <;>
    first | rfl | ring

theorem section_monotone_upper {p da db b c lower upper τ v : ℝ}
    (hp : 2 < p) (hτ : (1/2:ℝ)≤τ) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c) (hbU : b≤upper) (hcU : c≤upper)
    (hdb : lower≤db)
    (gate : (db-lower)*((1-τ)/τ)^(p-1)≤da-upper) :
    MonotoneOn (fun t ↦ sectionDefect p da db b c t v) (Set.Icc τ 1) := by
  have derivAt t := section_derivative p da db b c t v hp
  have hτpos : 0<τ := by linarith
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ 1)
    (fun _ _ ↦ (derivAt _).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (derivAt _).hasDerivWithinAt)
  intro u hu
  have huMem : u ∈ Set.Icc τ 1 := interior_subset hu
  have hupos : 0<u := hτpos.trans_le huMem.1
  have hOdds : (1-u)/u≤(1-τ)/τ := (div_le_div_iff₀ hupos hτpos).2 (by nlinarith only [huMem.1])
  have hPow := Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr huMem.2) hupos.le) hOdds (by linarith : 0≤p-1)
  have hOrder := (mul_le_mul_of_nonneg_left hPow (sub_nonneg.mpr hdb)).trans gate
  have hScale := mul_le_mul_of_nonneg_right hOrder (Real.rpow_nonneg hupos.le (p-1))
  rw [mul_assoc, ← Real.mul_rpow (div_nonneg (sub_nonneg.mpr huMem.2) hupos.le) hupos.le,
    div_mul_cancel₀ _ hupos.ne'] at hScale
  have hB := inward_power_bound (show 1≤p-1 by linarith) (hτ.trans huMem.1) huMem.2 hv hv₁ hL hbL hcL hbU hcU
  rw [show signedPower (p-1) u=u^(p-1) by simp [signedPower,hupos.le],
    show signedPower (p-1) (1-u)=(1-u)^(p-1) by simp [signedPower,sub_nonneg.mpr huMem.2]]
  apply mul_nonneg (by linarith : 0≤p)
  nlinarith only [hB,hScale]

private theorem section_reflect (p da db b c u v : ℝ) :
    sectionDefect p da db b c (1-u) v = sectionDefect p db da c b u v := by
  unfold sectionDefect
  rw [show 1-(1-u)=u by ring, show 1-u-v=-(u+v-1) by ring,
    show 1-u+v-1=-(u-v) by ring, abs_neg, abs_neg]
  ring

/-- Clamp each coordinate to the symmetric interval of possible minimizers. -/
def centralClamp (τ u : ℝ) : ℝ := max (1-τ) (min τ u)

theorem section_centralClamp {p da db b c lower upper τ u v : ℝ}
    (hp : 2 < p) (hτ : (1/2:ℝ)≤τ) (hτ₁ : τ≤1)
    (hu : 0≤u) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c) (hbU : b≤upper) (hcU : c≤upper)
    (hda : lower≤da) (hdb : lower≤db)
    (gateHi : (db-lower)*((1-τ)/τ)^(p-1)≤da-upper)
    (gateLo : (da-lower)*((1-τ)/τ)^(p-1)≤db-upper) :
    sectionDefect p da db b c (centralClamp τ u) v ≤ sectionDefect p da db b c u v := by
  have hRange : 1-τ ≤ τ := by linarith
  by_cases hHi : τ ≤ u
  · rw [centralClamp, min_eq_left hHi, max_eq_right hRange]
    exact section_monotone_upper hp hτ hv hv₁ hL hbL hcL hbU hcU hdb gateHi
      ⟨le_rfl,hτ₁⟩ ⟨hHi,hu₁⟩ hHi
  by_cases hLo : u ≤ 1-τ
  · rw [centralClamp, min_eq_right (le_of_not_ge hHi), max_eq_left hLo]
    have hMono := section_monotone_upper hp hτ hv hv₁ hL hcL hbL hcU hbU hda gateLo
    have hRefl := hMono ⟨le_rfl,hτ₁⟩ (b := 1-u) ⟨by linarith,by linarith⟩ (by linarith)
    change sectionDefect p db da c b τ v ≤ sectionDefect p db da c b (1-u) v at hRefl
    rw [← section_reflect p da db b c τ v, ← section_reflect p da db b c (1-u) v,
      show 1-(1-u)=u by ring] at hRefl
    exact hRefl
  · rw [centralClamp, min_eq_right (le_of_not_ge hHi), max_eq_right (le_of_not_ge hLo)]

noncomputable def squareDefect (p da db dc dd a b c u v : ℝ) : ℝ :=
  sectionDefect p da db b c u v + dc*|v|^p+dd*|1-v|^p-a

private theorem square_swap (p da db dc dd a b c u v : ℝ) :
    squareDefect p da db dc dd a b c u v = squareDefect p dc dd da db a b c v u := by
  unfold squareDefect sectionDefect
  rw [abs_sub_comm u v, show u+v-1=v+u-1 by ring]
  ring

theorem square_centralClamp {p da db dc dd a b c lower upper τ u v : ℝ}
    (hp : 2 < p) (hτ : (1/2:ℝ)≤τ) (hτ₁ : τ≤1)
    (hu : 0≤u) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c) (hbU : b≤upper) (hcU : c≤upper)
    (hda : lower≤da) (hdb : lower≤db) (hdc : lower≤dc) (hdd : lower≤dd)
    (gateUHi : (db-lower)*((1-τ)/τ)^(p-1)≤da-upper)
    (gateULo : (da-lower)*((1-τ)/τ)^(p-1)≤db-upper)
    (gateVHi : (dd-lower)*((1-τ)/τ)^(p-1)≤dc-upper)
    (gateVLo : (dc-lower)*((1-τ)/τ)^(p-1)≤dd-upper) :
    squareDefect p da db dc dd a b c (centralClamp τ u) (centralClamp τ v) ≤
      squareDefect p da db dc dd a b c u v := by
  have hU := section_centralClamp hp hτ hτ₁ hu hu₁ hv hv₁ hL hbL hcL hbU hcU hda hdb gateUHi gateULo
  have hclLo : 0≤centralClamp τ u := (sub_nonneg.mpr hτ₁).trans (le_max_left _ _)
  have hclHi : centralClamp τ u≤1 := max_le (by linarith) ((min_le_left _ _).trans hτ₁)
  have hV := section_centralClamp hp hτ hτ₁ hv hv₁ hclLo hclHi hL hbL hcL hbU hcU hdc hdd gateVHi gateVLo
  calc
    squareDefect p da db dc dd a b c (centralClamp τ u) (centralClamp τ v) =
        squareDefect p dc dd da db a b c (centralClamp τ v) (centralClamp τ u) := square_swap ..
    _ ≤ squareDefect p dc dd da db a b c v (centralClamp τ u) := by unfold squareDefect; linarith only [hV]
    _ = squareDefect p da db dc dd a b c (centralClamp τ u) v := square_swap ..
    _ ≤ squareDefect p da db dc dd a b c u v := by unfold squareDefect; linarith only [hU]


/-- A triple forward difference of the power function on nonnegative arguments. -/
theorem triple_power_difference {p x y z : ℝ} (hp : 2≤p)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    (x+y)^p+(x+z)^p+(y+z)^p ≤ (x+y+z)^p+x^p+y^p+z^p := by
  rcases hp.eq_or_lt with h | hp
  · rw [← h]
    simp only [Real.rpow_two]
    ring_nf
    exact le_rfl
  let F (t : ℝ) := |x+y+t|^p-|x+t|^p-|y+t|^p+|t|^p
  have derivativeAt t : HasDerivAt F (p*(signedPower (p-1) (x+y+t) -
      signedPower (p-1) (x+t) - signedPower (p-1) (y+t) + signedPower (p-1) t)) t := by
    have ha := (abs_power_derivative (x+y+t) hp).comp t
      ((hasDerivAt_const t (x+y)).add (hasDerivAt_id t))
    have hb := (abs_power_derivative (x+t) hp).comp t
      ((hasDerivAt_const t x).add (hasDerivAt_id t))
    have hc := (abs_power_derivative (y+t) hp).comp t
      ((hasDerivAt_const t y).add (hasDerivAt_id t))
    convert ((ha.sub hb).sub hc).add (abs_power_derivative t hp) using 1 <;> first | rfl | ring
  have monotone : MonotoneOn F (Set.Icc 0 z) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun _ _ ↦ (derivativeAt _).continuousAt.continuousWithinAt)
      (fun _ _ ↦ (derivativeAt _).hasDerivWithinAt)
    intro t ht
    have ht₀ : 0≤t := (interior_subset ht).1
    have inc := translated_power_difference (r := p-1) (c := x) (x := t) (y := y+t)
      (by linarith) hx ht₀ (by linarith)
    simp only [signedPower, if_pos (by positivity : 0≤x+y+t), if_pos (by positivity : 0≤x+t),
      if_pos (by positivity : 0≤y+t), if_pos ht₀]
    apply mul_nonneg (by linarith)
    rw [show x+(y+t)=x+y+t by ring] at inc
    linarith only [inc]
  have hF : F 0 ≤ F z := monotone ⟨le_rfl,hz⟩ ⟨hz,le_rfl⟩ hz
  dsimp only [F] at hF
  simp only [add_zero, abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz,
    abs_of_nonneg (by positivity : 0≤x+y), abs_of_nonneg (by positivity : 0≤x+y+z),
    abs_of_nonneg (by positivity : 0≤x+z), abs_of_nonneg (by positivity : 0≤y+z),
    abs_zero, Real.zero_rpow (by linarith : p≠0)] at hF
  linarith only [hF]

theorem singleton_power_domination {p x y z a b c d e f g cap : ℝ}
    (hp : 2≤p) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hs : x+y+z=1)
    (hcap : 0≤cap) (ha : a≤cap) (hb : b≤cap) (hc : c≤cap)
    (hd : cap≤d) (he : cap≤e) (hf : cap≤f) (hg : cap≤g) :
    a*(1-x)^p+b*(1-y)^p+c*(1-z)^p ≤ d+e*x^p+f*y^p+g*z^p := by
  have diff := triple_power_difference hp hx hy hz
  rw [hs, Real.one_rpow, show x+y=1-z by linarith,
    show x+z=1-y by linarith, show y+z=1-x by linarith] at diff
  have upper := mul_le_mul_of_nonneg_left diff hcap
  have pq (t : ℝ) (ht : 0≤t) := Real.rpow_nonneg ht p
  have a' := mul_le_mul_of_nonneg_right ha (pq (1-x) (by linarith))
  have b' := mul_le_mul_of_nonneg_right hb (pq (1-y) (by linarith))
  have c' := mul_le_mul_of_nonneg_right hc (pq (1-z) (by linarith))
  have e' := mul_le_mul_of_nonneg_right he (pq x hx)
  have f' := mul_le_mul_of_nonneg_right hf (pq y hy)
  have g' := mul_le_mul_of_nonneg_right hg (pq z hz)
  linarith only [upper,a',b',c',hd,e',f',g']


private theorem normalized_power {p s x : ℝ} (hs : 0<s) :
    |x|^p=s^p*|x/s|^p := by
  calc
    |x|^p = |s*(x/s)|^p := by rw [mul_div_cancel₀ _ hs.ne']
    _ = s^p*|x/s|^p := by rw [abs_mul,abs_of_pos hs,Real.mul_rpow hs.le (abs_nonneg _)]

theorem singleton_scaled {p x y z a b c d e f g cap : ℝ}
    (hp : 2≤p) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hcap : 0≤cap) (ha : a≤cap) (hb : b≤cap) (hc : c≤cap)
    (hd : cap≤d) (he : cap≤e) (hf : cap≤f) (hg : cap≤g) :
    let s := x+y+z
    a*|s-x|^p+b*|s-y|^p+c*|s-z|^p ≤ d*|s|^p+e*|x|^p+f*|y|^p+g*|z|^p := by
  dsimp only
  let s := x+y+z
  change a*|s-x|^p+b*|s-y|^p+c*|s-z|^p ≤ d*|s|^p+e*|x|^p+f*|y|^p+g*|z|^p
  rcases (show 0≤s by dsimp [s]; positivity).eq_or_lt with h | hs
  · have hsum : x+y+z=0 := h.symm
    have h₁ : x=0 := by linarith
    have h₂ : y=0 := by linarith
    have h₃ : z=0 := by linarith
    simp [h₁,h₂,h₃,s,Real.zero_rpow (by linarith : p≠0)]
  have hs₀ : 0≤s^p := Real.rpow_nonneg hs.le _
  have hsum : x/s+y/s+z/s=1 := by rw [← add_div,← add_div]; exact div_self hs.ne'
  have h := singleton_power_domination hp (div_nonneg hx hs.le) (div_nonneg hy hs.le)
    (div_nonneg hz hs.le) hsum hcap ha hb hc hd he hf hg
  rw [normalized_power (x := s-x) hs, normalized_power (x := s-y) hs,
    normalized_power (x := s-z) hs, normalized_power (x := s) hs,
    normalized_power (x := x) hs, normalized_power (x := y) hs, normalized_power (x := z) hs]
  simp only [sub_div,div_self hs.ne',abs_one,Real.one_rpow,abs_of_nonneg (div_nonneg hx hs.le),
    abs_of_nonneg (div_nonneg hy hs.le),abs_of_nonneg (div_nonneg hz hs.le),
    abs_of_nonneg (show 0≤1-x/s by linarith [div_nonneg hy hs.le,div_nonneg hz hs.le]),
    abs_of_nonneg (show 0≤1-y/s by linarith [div_nonneg hx hs.le,div_nonneg hz hs.le]),
    abs_of_nonneg (show 0≤1-z/s by linarith [div_nonneg hx hs.le,div_nonneg hy hs.le])]
  nlinarith only [mul_le_mul_of_nonneg_left h hs₀]

theorem pair_scaled {p x y z v a b c d e f g : ℝ} (hp : 2≤p)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hv : 0≤v) (hsum : x+y=z+v)
    (square : ∀ u t : ℝ, 0≤u → u≤1 → 0≤t → t≤1 →
      0≤squareDefect p d e f g a b c u t) :
    a*|x+y|^p+b*|x-z|^p+c*|x-v|^p ≤ d*|x|^p+e*|y|^p+f*|z|^p+g*|v|^p := by
  let s := x+y
  change a*|s|^p+b*|x-z|^p+c*|x-v|^p ≤ _
  rcases (show 0≤s by exact add_nonneg hx hy).eq_or_lt with h | hs
  · have hxy : x+y=0 := h.symm
    have h₁ : x=0 := by linarith
    have h₂ : y=0 := by linarith
    have h₃ : z=0 := by linarith
    have h₄ : v=0 := by linarith
    simp [h₁,h₂,h₃,h₄,s,Real.zero_rpow (by linarith : p≠0)]
  have hxy : x/s+y/s=1 := by rw [← add_div]; exact div_self hs.ne'
  have hzv : z/s+v/s=1 := by rw [← add_div,← hsum]; exact div_self hs.ne'
  have h := square (x/s) (z/s) (div_nonneg hx hs.le) (by linarith [div_nonneg hy hs.le])
    (div_nonneg hz hs.le) (by linarith [div_nonneg hv hs.le])
  unfold squareDefect sectionDefect at h
  rw [show 1-x/s=y/s by linarith, show 1-z/s=v/s by linarith,
    show x/s+z/s-1=x/s-v/s by linarith] at h
  rw [normalized_power (x := s) hs, normalized_power (x := x-z) hs, normalized_power (x := x-v) hs,
    normalized_power (x := x) hs, normalized_power (x := y) hs,
    normalized_power (x := z) hs, normalized_power (x := v) hs]
  simp only [sub_div,div_self hs.ne',abs_one,Real.one_rpow]
  have hScaled := mul_nonneg (Real.rpow_nonneg hs.le p) h
  nlinarith only [hScaled]


theorem zero_sum_power_domination {p a b c d e f g cap : ℝ} (hp : 2≤p)
    (hcap : 0≤cap) (ha : a≤cap) (hb : b≤cap) (hc : c≤cap)
    (hd : cap≤d) (he : cap≤e) (hf : cap≤f) (hg : cap≤g)
    (ab : ∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 → 0≤squareDefect p d e f g a b c u v)
    (ac : ∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 → 0≤squareDefect p d f e g b a c u v)
    (ad : ∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 → 0≤squareDefect p d g e f c a b u v)
    {x₀ x₁ x₂ x₃ : ℝ} (hsum : x₀+x₁+x₂+x₃=0) :
    a*|x₀+x₁|^p+b*|x₀+x₂|^p+c*|x₀+x₃|^p ≤ d*|x₀|^p+e*|x₁|^p+f*|x₂|^p+g*|x₃|^p := by
  have pos (x y z t : ℝ) (hs : x+y+z+t=0) (hx : 0≤x) :
      a*|x+y|^p+b*|x+z|^p+c*|x+t|^p ≤ d*|x|^p+e*|y|^p+f*|z|^p+g*|t|^p := by
    by_cases hy : 0≤y <;> by_cases hz : 0≤z <;> by_cases ht : 0≤t
    · have h₁ : x=0 := by linarith
      have h₂ : y=0 := by linarith
      have h₃ : z=0 := by linarith
      have h₄ : t=0 := by linarith
      simp [h₁,h₂,h₃,h₄,Real.zero_rpow (by linarith : p≠0)]
    · have h := singleton_scaled hp hx hy hz hcap hc hb ha hg hd he hf
      dsimp only at h
      rw [show x+y+z-x=-(x+t) by linarith only [hs], show x+y+z-y=x+z by ring,
        show x+y+z-z=x+y by ring, show x+y+z= -t by linarith only [hs],abs_neg,abs_neg] at h
      linarith only [h]
    · have h := singleton_scaled hp hx hy ht hcap hb hc ha hf hd he hg
      dsimp only at h
      rw [show x+y+t-x=-(x+z) by linarith only [hs], show x+y+t-y=x+t by ring,
        show x+y+t-t=x+y by ring, show x+y+t= -z by linarith only [hs],abs_neg,abs_neg] at h
      linarith only [h]
    · have h := pair_scaled hp hx hy (show 0≤-z by linarith) (show 0≤-t by linarith)
        (show x+y= -z+(-t) by linarith only [hs]) ab
      simpa only [sub_neg_eq_add,abs_neg] using h
    · have h := singleton_scaled hp hx hz ht hcap ha hc hb he hd hf hg
      dsimp only at h
      rw [show x+z+t-x=-(x+y) by linarith only [hs], show x+z+t-z=x+t by ring,
        show x+z+t-t=x+z by ring, show x+z+t= -y by linarith only [hs],abs_neg,abs_neg] at h
      linarith only [h]
    · have h := pair_scaled hp hx hz (show 0≤-y by linarith) (show 0≤-t by linarith)
        (show x+z= -y+(-t) by linarith only [hs]) ac
      simp only [sub_neg_eq_add,abs_neg] at h
      linarith only [h]
    · have h := pair_scaled hp hx ht (show 0≤-y by linarith) (show 0≤-z by linarith)
        (show x+t= -y+(-z) by linarith only [hs]) ad
      simp only [sub_neg_eq_add,abs_neg] at h
      linarith only [h]
    · have h := singleton_scaled hp (show 0≤-y by linarith) (show 0≤-z by linarith)
        (show 0≤-t by linarith) hcap ha hb hc hd he hf hg
      dsimp only at h
      rw [show -y+(-z)+(-t)=x by linarith only [hs]] at h
      simpa only [sub_neg_eq_add,abs_neg] using h
  by_cases hx₀ : 0≤x₀
  · exact pos x₀ x₁ x₂ x₃ hsum hx₀
  · have h := pos (-x₀) (-x₁) (-x₂) (-x₃) (by linarith only [hsum]) (by linarith)
    simpa only [← neg_add,abs_neg] using h


private theorem signedPower_le_one {r x : ℝ} (hr : 0<r) (hx : x≤1) : signedPower r x≤1 := by
  by_cases h : 0≤x
  · rw [signedPower,if_pos h,← Real.one_rpow r]
    exact Real.rpow_le_rpow h hx hr.le
  · rw [signedPower_of_nonpos hr (le_of_not_ge h)]
    have := Real.rpow_nonneg (show 0≤-x by linarith) r
    linarith

/-- A large diagonal coefficient forces its coordinate to be small. -/
theorem section_monotone_of_large_diagonal {p da db b c τ v : ℝ} (hp : 2<p)
    (hτ : 0≤τ) (hv : 0≤v) (hv₁ : v≤1)
    (hda : 0≤da) (hdb : 0≤db) (hb : 0≤b) (hc : 0≤c)
    (gate : db+b+c≤da*τ^(p-1)) :
    MonotoneOn (fun t ↦ sectionDefect p da db b c t v) (Set.Icc τ 1) := by
  have dt t := section_derivative p da db b c t v hp
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ 1)
    (fun _ _ ↦ (dt _).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (dt _).hasDerivWithinAt)
  intro u hu
  have hMem : u ∈ Set.Icc τ 1 := interior_subset hu
  have hr : 0<p-1 := by linarith
  have hPos : 0≤u := hτ.trans hMem.1
  have hPower := Real.rpow_le_rpow hτ hMem.1 hr.le
  have hLeft := gate.trans (mul_le_mul_of_nonneg_left hPower hda)
  have hR1 := mul_le_mul_of_nonneg_left (signedPower_le_one hr (show 1-u≤1 by linarith)) hdb
  have hR2 := mul_le_mul_of_nonneg_left (signedPower_le_one hr (show u-v≤1 by linarith [hMem.2])) hb
  have hR3 := mul_le_mul_of_nonneg_left (signedPower_le_one hr (show u+v-1≤1 by linarith [hMem.2])) hc
  rw [signedPower,if_pos hPos]
  apply mul_nonneg (by linarith : 0≤p)
  linarith only [hLeft,hR1,hR2,hR3]

theorem sparse_weight_clamp {p w db b c τ u v : ℝ} (hp : 2<p) (hw : 0<w)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hdb : 0≤db) (hb : 0≤b) (hc : 0≤c) (gate : db+b+c≤(τ/w)^(p-1)) :
    sectionDefect p (w^(1-p)) db b c (min τ u) v ≤ sectionDefect p (w^(1-p)) db b c u v := by
  rcases le_total u τ with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    have prod : (τ/w)^(p-1)=w^(1-p)*τ^(p-1) := by
      rw [Real.div_rpow hτ hw.le,show 1-p=-(p-1) by ring,Real.rpow_neg hw.le,div_eq_mul_inv,mul_comm]
    rw [prod] at gate
    exact section_monotone_of_large_diagonal hp hτ hv hv₁ (Real.rpow_nonneg hw.le _) hdb hb hc gate
      ⟨le_rfl,hτ₁⟩ ⟨h,hu₁⟩ h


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


theorem zero_strip_variation_margin {p y y₀ S B : ℝ} (hp : 2<p)
    (hS : signedPower (p-1) y₀=S) :
    (p-1)*(B-|y₀|^p)+(2:ℝ)^(2-p)*|y-y₀|^p ≤ |y|^p-p*S*y+(p-1)*B := by
  have gap := power_bregman (a := y₀) (b := y) hp
  have prod := signedPower_mul_self (x := y₀) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring,hS] at prod
  rw [hS] at gap
  nlinarith only [gap,congrArg (fun x : ℝ ↦ p*x) prod]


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

/-- The numerator at the interpolated exponent is bounded by its endpoint chord. -/
theorem log_affine_moment_chord {p₀ p₁ t b₀ b₁ x : ℝ}
    (hp₀ : 0<p₀) (hp₁ : 0<p₁) (ht : 0≤t) (ht₁ : t≤1) (hb₀ : 0<b₀) (hb₁ : 0<b₁) :
    (b₀^(1-t)*b₁^t)*|x|^((1-t)*p₀+t*p₁) ≤ (1-t)*(b₀*|x|^p₀)+t*(b₁*|x|^p₁) := by
  by_cases hx : x=0
  · have exponent : 0<(1-t)*p₀+t*p₁ := by
      rcases ht.eq_or_lt with h | h
      · simp [← h,hp₀]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) hp₀.le) (mul_pos h hp₁)
    simp [hx,Real.zero_rpow hp₀.ne',Real.zero_rpow hp₁.ne',Real.zero_rpow exponent.ne']
  have base : 0 < |x| := abs_pos.mpr hx
  calc
    _ = (b₀*|x|^p₀)^(1-t)*(b₁*|x|^p₁)^t := by
      rw [Real.mul_rpow hb₀.le (Real.rpow_nonneg base.le _),
        Real.mul_rpow hb₁.le (Real.rpow_nonneg base.le _),
        ← Real.rpow_mul base.le,← Real.rpow_mul base.le,Real.rpow_add base]
      ring_nf
    _ ≤ _ := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht₁) ht
      (mul_nonneg hb₀.le (Real.rpow_nonneg base.le _)) (mul_nonneg hb₁.le (Real.rpow_nonneg base.le _)) (by ring)

/-- Geometric interpolation of the dual coefficients gives an arithmetic
bound on the primal budget, with reciprocal-exponent interpolation weights. -/
theorem budget_log_affine_chord {r₀ r₁ t a₀ a₁ : ℝ}
    (hr₀ : 0<r₀) (hr₁ : 0<r₁) (ht : 0≤t) (ht₁ : t≤1) (ha₀ : 0<a₀) (ha₁ : 0<a₁) :
    let r := (1-t)*r₀+t*r₁
    ((a₀^(-r₀))^(1-t)*(a₁^(-r₁))^t)^(-1/r)
      ≤ ((1-t)*r₀/r)*a₀+(t*r₁/r)*a₁ := by
  dsimp only
  let r := (1-t)*r₀+t*r₁
  change ((a₀^(-r₀))^(1-t)*(a₁^(-r₁))^t)^(-1/r)≤((1-t)*r₀/r)*a₀+(t*r₁/r)*a₁
  have hr : 0<r := by
    rcases ht.eq_or_lt with h | h
    · simp [r,← h,hr₀]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) hr₀.le) (mul_pos h hr₁)
  have lam₀ : 0≤(1-t)*r₀/r := div_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) hr₀.le) hr.le
  have lam₁ : 0≤t*r₁/r := div_nonneg (mul_nonneg ht hr₁.le) hr.le
  rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg ha₀.le _) _)
    (Real.rpow_nonneg (Real.rpow_nonneg ha₁.le _) _),← Real.rpow_mul,← Real.rpow_mul,
    ← Real.rpow_mul,← Real.rpow_mul]
  · rw [show (-r₀)*((1-t)*(-1/r))=(1-t)*r₀/r by ring,
      show (-r₁)*(t*(-1/r))=t*r₁/r by ring]
    exact Real.geom_mean_le_arith_mean2_weighted lam₀ lam₁ ha₀.le ha₁.le (by rw [← add_div]; exact div_self hr.ne')
  all_goals positivity


/-- An affine lower comparison checked at weight vertices is valid at every
convex combination of those vertices. -/
theorem affine_domination_of_vertices {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {r : ℝ} (hr : r≤0) (mix : ν → ℝ) (hw : ∀ v, 0≤mix v) (hmass : ∑ v,mix v=1)
    (c : ι → ℝ) (hc : ∀ i, 0<c i) (w : ν → ι → ℝ) (hPositive : ∀ i, 0<∑ v,mix v*w v i)
    (β : ν → κ → ℝ) (A : κ → ℝ) (B : ι → ℝ) (hB : ∀ i, 0≤B i)
    (hVertices : ∀ v, (∑ j,β v j*A j) ≤
        ∑ i,((c i)^r+(r*(c i)^(r-1))*(w v i-c i))*B i) :
    (∑ j,(∑ v,mix v*β v j)*A j) ≤ ∑ i,(∑ v,mix v*w v i)^r*B i := by
  let L (i : ι) (x : ℝ) := (r*(c i)^(r-1))*x+((c i)^r-(r*(c i)^(r-1))*c i)
  have affine (i : ι) (x : ℝ) : L i x=(c i)^r+(r*(c i)^(r-1))*(x-c i) := by dsimp [L]; ring
  have weights (i : ι) : (∑ v,mix v*L i (w v i))=L i (∑ v,mix v*w v i) := by
    dsimp [L]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Finset.mul_sum,hmass,one_mul]
    apply congrArg₂ (·+·) _ rfl
    apply Finset.sum_congr rfl
    intro v _
    ring
  calc
    _ = ∑ v,mix v*(∑ j,β v j*A j) := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ v,mix v*(∑ i,L i (w v i)*B i) := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (hw v)
      simpa only [affine] using hVertices v
    _ = ∑ i,L i (∑ v,mix v*w v i)*B i := by
      simp only [Finset.mul_sum,← mul_assoc,← weights,Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (by rw [affine]; exact negative_power_tangent hr (hPositive i) (hc i)) (hB i)

theorem budget_of_vertex_coefficients {ι ν : Type*} [Fintype ι] [Fintype ν]
    {r : ℝ} (hr : r≤0) (mix : ν → ℝ) (hw : ∀ v, 0≤mix v) (hmass : ∑ v,mix v=1)
    (β : ν → ι → ℝ) (hβ : ∀ v i, 0<β v i) (C : ν → ℝ)
    (hC : ∀ v, (∑ i,(β v i)^r)≤C v) :
    (∑ i,(∑ v,mix v*β v i)^r)≤∑ v,mix v*C v := by
  calc
    _ ≤ ∑ i,∑ v,mix v*(β v i)^r := by
      apply Finset.sum_le_sum
      intro i _
      exact (convex_negative_power hr).map_sum_le (fun v _ ↦ hw v) hmass (fun v _ ↦ hβ v i)
    _ = ∑ v,mix v*(∑ i,(β v i)^r) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hC v) (hw v)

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


theorem cyclic_trial_one_lower {p : ℝ} (hp : (11/4:ℝ)≤p) :
    (253/250:ℝ)≤(3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1)) := by
  have hp₀ : 0<p := by linarith
  have hroot₁ : 1<(3:ℝ)^(1/p) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3)
      (one_div_pos.mpr hp₀)
    simpa only [Real.one_rpow] using h
  have hroot_upper : (3:ℝ)^(1/p)≤759/509 := by
    have hlo : (1/p:ℝ)≤4/11 := (div_le_iff₀ hp₀).2 (by linarith)
    calc
      _ ≤ (3:ℝ)^(4/11:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
      _ ≤ 759/509 := by
        apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : (0:ℝ)<11)).1
        rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤3),show (4/11:ℝ)*11=4 by norm_num,
          ← Nat.cast_ofNat (R := ℝ) (n := 4),Real.rpow_natCast,
          ← Nat.cast_ofNat (R := ℝ) (n := 11),Real.rpow_natCast]
        norm_num
  apply (le_div_iff₀ (by linarith only [hroot₁] : 0<3*((3:ℝ)^(1/p)-1))).2
  linarith only [hroot_upper]


theorem small_weight_exclusion_above_275 {p K w δ : ℝ}
    (hpL : (11/4:ℝ)≤p) (hpU : p≤(33/10:ℝ)) (hK : (253/250:ℝ)≤K)
    (hw : 0≤w) (hwU : w≤(47/100:ℝ))
    (hcap : w*(1/K)^(p/(p-1))+(1-w)*(2-1/K)^(p/(p-1)) < 1+2*δ) :
    (27/52900:ℝ)<δ := by
  have hq : (33/23:ℝ)≤p/(p-1) := (le_div_iff₀ (by linarith : 0<p-1)).2 (by linarith)
  have hK₀ : 0<K := by linarith only [hK]
  have hMoment := light_cap_lower (q := p/(p-1)) (by linarith only [hq])
    (by linarith only [hK]) hw (by linarith only [hwU])
  have hInv : 1/K≤250/253 := (div_le_iff₀ hK₀).2 (by linarith only [hK])
  have h1 : (3/50:ℝ)≤1-2*w := by linarith only [hwU]
  have h2 : (3/253:ℝ)≤1-1/K := by linarith only [hInv]
  have prod := mul_le_mul h1 h2 (by norm_num : (0:ℝ)≤3/253) (by linarith only [h1])
  have prodq := mul_le_mul hq prod (by positivity : 0≤(3/50:ℝ)*(3/253)) (by linarith only [hq])
  linarith only [prodq,hMoment,hcap]


theorem light_cap_quadratic {q K w : ℝ} (hqL : (33/23:ℝ)≤q) (hqU : q≤2)
    (hK : 1≤K) (hw : w≤1/2) :
    1+(3/20)*(1-1/K)^2≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  let d := 1-1/K
  have Kpos : 0<K := zero_lt_one.trans_le hK
  have h_inv : 0<1/K := one_div_pos.mpr Kpos
  have hd₀ : 0≤d := sub_nonneg.mpr ((div_le_iff₀ Kpos).2 (by simpa using hK))
  have hd₁ : d<1 := by dsimp [d]; linarith
  let G (x : ℝ) := x^q-(3/20)*(x-1)^2
  let D (x : ℝ) := q*x^(q-1)-(3/10)*(x-1)
  let DD (x : ℝ) := q*(q-1)*x^(q-2)-3/10
  have d₁ (x : ℝ) (hx : 0<x) : HasDerivAt G (D x) x := by
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := q) (Or.inl hx.ne')).sub
      ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul (3/20))
    convert h using 1 <;> first | rfl | (dsimp [D]; simp; ring)
  have d₂ (x : ℝ) (hx : 0<x) : HasDerivAt D (DD x) x := by
    have h := ((Real.hasDerivAt_rpow_const (x := x) (p := q-1) (Or.inl hx.ne')).const_mul q).sub
      (((hasDerivAt_id x).sub_const 1).const_mul (3/10))
    convert h using 1 <;> first | rfl | (dsimp [DD]; simp; ring)
  have positive (x : ℝ) (hx : x∈Icc (1-d) (1+d)) : 0<x := by linarith only [hx.1,hd₁]
  have lower (x : ℝ) (hx : x∈Icc (1-d) (1+d)) : 0≤DD x := by
    have powLower : (1/2:ℝ)≤x^(q-2) := by
      have bound := Real.rpow_le_rpow_of_nonpos (positive x hx) (by linarith only [hx.2,hd₁] : x≤2)
        (sub_nonpos.mpr hqU)
      have tiny := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by linarith only [hqL] : (-1:ℝ)≤q-2)
      rw [Real.rpow_neg_one] at tiny
      norm_num at tiny
      exact tiny.trans bound
    have product := mul_le_mul (show (33/23:ℝ)≤q from hqL) (show (10/23:ℝ)≤q-1 by linarith)
      (by norm_num : (0:ℝ)≤10/23) (by linarith)
    have combined := mul_le_mul product powLower (by norm_num : (0:ℝ)≤1/2) (by linarith only [product])
    dsimp [DD]
    linarith only [combined]
  have cv : ConvexOn ℝ (Icc (1-d) (1+d)) G := convexOn_of_hasDerivWithinAt2_nonneg
    (convex_Icc _ _) (fun x hx ↦ (d₁ x (positive x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (d₁ x (positive x (interior_subset hx))).hasDerivWithinAt)
    (fun x hx ↦ (d₂ x (positive x (interior_subset hx))).hasDerivWithinAt)
    (fun x hx ↦ lower x (interior_subset hx))
  have jensen := cv.2 (show 1-d∈Icc (1-d) (1+d) from ⟨le_rfl,by linarith⟩)
    (show 1+d∈Icc (1-d) (1+d) from ⟨by linarith,le_rfl⟩)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul] at jensen
  rw [show (1/2:ℝ)*(1-d)+1/2*(1+d)=1 by ring] at jensen
  dsimp only [G] at jensen
  simp only [Real.one_rpow] at jensen
  have average : 1+(3/20)*d^2≤(1/2:ℝ)*(1-d)^q+(1/2)*(1+d)^q := by nlinarith only [jensen]
  have ordered := Real.rpow_le_rpow (by linarith : 0≤1-d) (by linarith : 1-d≤1+d)
    (by linarith only [hqL] : 0≤q)
  have shifted := mul_le_mul_of_nonneg_left ordered (by linarith only [hw] : 0≤1/2-w)
  have rise : (1/2:ℝ)*(1-d)^q+(1/2)*(1+d)^q≤w*(1-d)^q+(1-w)*(1+d)^q := by nlinarith only [shifted]
  have lowerEnd : 1-d=1/K := by dsimp [d]; ring
  have upperEnd : 1+d=2-1/K := by dsimp [d]; ring
  have h := average.trans rise
  rw [lowerEnd,upperEnd] at h
  exact h


/-- Averaging the two symmetric second derivatives gives the quadratic coefficient
at the center throughout the full interval. -/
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


theorem half_contact_exclusion_above_275 {p K w δ : ℝ}
    (hpL : (11/4:ℝ)≤p) (hpU : p≤(33/10:ℝ)) (hK : (253/250:ℝ)≤K) (hw : w≤1/2)
    (hcap : w*(1/K)^(p/(p-1))+(1-w)*(2-1/K)^(p/(p-1)) < 1+2*δ) :
    (1/100000:ℝ)<δ := by
  have hp₀ : 0<p-1 := by linarith
  have hqL : (33/23:ℝ)≤p/(p-1) := (le_div_iff₀ hp₀).2 (by linarith)
  have hqU : p/(p-1)≤2 := (div_le_iff₀ hp₀).2 (by linarith)
  have hK₀ : 0<K := by linarith only [hK]
  have hInv : 1/K≤250/253 := (div_le_iff₀ hK₀).2 (by linarith only [hK])
  have hStep : (3/253:ℝ)≤1-1/K := by linarith only [hInv]
  have hSquare := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/253) hStep 2
  have hQuadratic := light_cap_quadratic hqL hqU (by linarith only [hK]) hw
  linarith only [hSquare,hQuadratic,hcap]


/-- A Hessian lower bound pays for the displacement of a sampled center
from a true stationary point. The path is parameterized on the unit interval. -/
theorem lower_of_two_direction_curvature {m gx gy dx dy : ℝ} {F D DD : ℝ → ℝ}
    (hm : 0<m) (hF : ContinuousOn F (Icc 0 1))
    (hD₀ : HasDerivAt F (gx*dx+gy*dy) 0) (hOrigin : D 0=gx*dx+gy*dy)
    (hD : ∀ x ∈ interior (Icc 0 1), HasDerivWithinAt F (D x) (interior (Icc 0 1)) x)
    (hDD : ∀ x ∈ interior (Icc 0 1), HasDerivWithinAt D (DD x) (interior (Icc 0 1)) x)
    (hBound : ∀ x ∈ interior (Icc 0 1), m*(dx^2+dy^2)≤DD x) :
    F 0-(gx^2+gy^2)/(2*m)≤F 1 := by
  have start : HasDerivAt F (D 0) 0 := hOrigin.symm ▸ hD₀
  have taylor := upper_taylor_of_second_derivative (s := (1:ℝ))
    (M := -m*(dx^2+dy^2)) zero_le_one hF.neg start.neg
    (fun x hx ↦ (hD x hx).neg) (fun x hx ↦ (hDD x hx).neg)
    (fun x hx ↦ by rw [neg_mul]; exact neg_le_neg (hBound x hx))
  simp only [Pi.neg_apply,one_mul,one_pow,mul_one,hOrigin] at taylor
  have center : -(gx^2+gy^2)/(2*m)≤gx*dx+gy*dy+(m/2)*(dx^2+dy^2) := by
    apply (div_le_iff₀ (by positivity : 0<2*m)).2
    nlinarith only [sq_nonneg (m*dx+gx),sq_nonneg (m*dy+gy)]
  rw [neg_div] at center
  nlinarith only [taylor,center]


end HlawkaDualInterpolation
end

section
open Set Real
open scoped BigOperators

namespace HlawkaDualHalfFar

private noncomputable def exponentPower (x p : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (Real.log x * p)

private theorem exponentPower_eq {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    exponentPower x p = x ^ p := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [exponentPower, Real.zero_rpow hp.ne']
  · simp [exponentPower, h.ne', Real.rpow_def_of_pos h]

private theorem exponentPower_derivative (x p : ℝ) :
    HasDerivAt (exponentPower x) (Real.log x * exponentPower x p) p := by
  by_cases hx : x = 0
  · subst x
    rw [show exponentPower 0 = fun _ ↦ 0 by funext q; simp [exponentPower]]
    simpa using hasDerivAt_const p (0 : ℝ)
  · rw [show exponentPower x = fun t ↦ Real.exp (Real.log x * t) by
      funext q; simp [exponentPower, hx]]
    convert (((hasDerivAt_id' p).const_mul (Real.log x)).exp) using 1
    ring

private theorem exponentPower_curvature {x p : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hp : (27/10 : ℝ) ≤ p) :
    0 ≤ Real.log x ^ 2 * exponentPower x p ∧
    Real.log x ^ 2 * exponentPower x p ≤ (2/25 : ℝ) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    norm_num [exponentPower]
  have hp₀ : 0 < p := by linarith
  rw [exponentPower_eq h.le hp₀, Real.rpow_def_of_pos h]
  refine ⟨by positivity, ?_⟩
  let y := -Real.log x * p / 2
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos h.le hx₁)) hp₀.le) (by norm_num)
  have scaled : (y * Real.exp (-y)) ^ 2 ≤ Real.exp (-1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (Real.mul_exp_neg_le_exp_neg_one y) 2
  have hsv : Real.exp (2 : ℝ) ≥ 7 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2:ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ] at hsum ⊢
    exact hsum
  have hexp : Real.exp (-1 : ℝ) ^ 2 ≤ 1 / 7 := by
    rw [pow_two, ← Real.exp_add, show (-1:ℝ)+(-1) = -(2:ℝ) by norm_num, Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7) hsv
  have hform : (y * Real.exp (-y)) ^ 2 =
      (p/2)^2 * (Real.log x ^ 2 * Real.exp (Real.log x * p)) := by
    rw [mul_pow, pow_two (Real.exp (-y)), ← Real.exp_add,
      show -y + -y = Real.log x * p by dsimp [y]; ring]
    dsimp [y]
    ring
  rw [hform] at scaled
  have hsmall : ((27/20 : ℝ)^2) * (Real.log x ^ 2 * Real.exp (Real.log x * p)) ≤
      (p/2)^2 * (Real.log x ^ 2 * Real.exp (Real.log x * p)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith only [hsmall.trans (scaled.trans hexp)]

/-- An exponent interval costs at most its squared width divided by fifty.
The positive perspectives have total coefficient two, and the negative
perspectives only decrease the second derivative. -/
theorem exponent_lower_chord {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {z : κ → ℝ} {lo hi t : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, x i ∈ Icc 0 1) (hz : ∀ i, z i ∈ Icc 0 1)
    (hm : ∑ i, a i ≤ 2) (hlo : (27/10:ℝ) ≤ lo) (hInt : lo ≤ hi)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1-t)*(∑ i, a i*(x i)^lo - ∑ i, b i*(z i)^lo) +
      t*(∑ i, a i*(x i)^hi - ∑ i, b i*(z i)^hi) - (hi-lo)^2/50 ≤
        (∑ i, a i*(x i)^((1-t)*lo+t*hi) - ∑ i, b i*(z i)^((1-t)*lo+t*hi)) := by
  let F p := ∑ i, a i*exponentPower (x i) p - ∑ i, b i*exponentPower (z i) p
  let D p := ∑ i, (a i * Real.log (x i))*exponentPower (x i) p -
    ∑ i, (b i * Real.log (z i))*exponentPower (z i) p
  let DD p := ∑ i, a i*(Real.log (x i)^2*exponentPower (x i) p) -
    ∑ i, b i*(Real.log (z i)^2*exponentPower (z i) p)
  have d p : HasDerivAt F (D p) p := by
    have left := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (x i) p).const_mul (a i))
    have right := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (z i) p).const_mul (b i))
    simpa only [F, D, mul_assoc] using left.fun_sub right
  have dd p : HasDerivAt D (DD p) p := by
    have left := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (x i) p).const_mul (a i * Real.log (x i)))
    have right := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (z i) p).const_mul (b i * Real.log (z i)))
    simpa only [D, DD, pow_two, mul_assoc] using left.fun_sub right
  have bound p (hp : p ∈ interior (Icc lo hi)) : DD p ≤ 4/25 := by
    have hp₀ := hlo.trans (interior_subset hp).1
    have hL : ∑ i, a i*(Real.log (x i)^2*exponentPower (x i) p) ≤ ∑ i, a i*(2/25:ℝ) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (exponentPower_curvature (hx i).1 (hx i).2 hp₀).2 (ha i)
    have hR : 0 ≤ ∑ i, b i*(Real.log (z i)^2*exponentPower (z i) p) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (exponentPower_curvature (hz i).1 (hz i).2 hp₀).1
    rw [← Finset.sum_mul] at hL
    dsimp only [DD]
    linarith only [hL, hR, hm]
  have chord := HlawkaDualInterpolation.lower_chord_of_second_derivative
    hInt ht ht₁ (by norm_num : (0:ℝ)≤4/25) (fun p _ ↦ (d p).continuousAt.continuousWithinAt)
    (fun p _ ↦ (d p).hasDerivWithinAt) (fun p _ ↦ (dd p).hasDerivWithinAt) bound
  have change p (hp : 0 < p) : F p = ∑ i, a i*(x i)^p - ∑ i, b i*(z i)^p := by
    simp only [F]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i * ·) (exponentPower_eq (hx i).1 hp)
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (b i * ·) (exponentPower_eq (hz i).1 hp)
  have hmean : lo ≤ (1-t)*lo+t*hi := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hInt)]
  rw [change lo (by linarith), change hi (by linarith), change _ (by linarith)] at chord
  nlinarith only [chord]


open HlawkaTwoPlusTwo

noncomputable def perspective (p m f : ℝ) : ℝ := m*|f/m|^p

theorem perspective_tangent {p m₀ f₀ m f : ℝ} (hp : 2 < p) (hm₀ : 0 < m₀) (hm : 0 < m) :
    ((1-p)*|f₀/m₀|^p)*m+(p*signedPower (p-1) (f₀/m₀))*f ≤ perspective p m f := by
  have hline (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < m₀ + (m-m₀)*t := by
    have h := mul_nonneg ht.1 hm.le
    rcases ht.2.eq_or_lt with h₁ | h₁
    · rw [h₁]; linarith
    · nlinarith only [mul_pos (sub_pos.mpr h₁) hm₀, h]
  have line := powPerspective_tangent (a := m₀) (b := m-m₀) (x := f₀) (v := f-f₀)
    hp (zero_le_one : (0:ℝ)≤1) hline
  have moment := signedPower_mul_self (x := f₀/m₀) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring] at moment
  simp only [powPerspective, powPerspectiveDeriv, mul_zero, add_zero, one_mul, mul_one,
    add_sub_cancel, perspective] at line ⊢
  convert line using 1
  rw [← moment]
  field_simp [hm₀.ne']
  ring

private theorem convex_abs_power {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun f : ℝ ↦ |f|^p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hTriangle : |a*x+b*y| ≤ a*|x|+b*|y| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  apply (Real.rpow_le_rpow (abs_nonneg _) hTriangle (zero_le_one.trans hp)).trans
  simpa only [smul_eq_mul] using (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab

theorem perspective_jensen {ι : Type*} [Fintype ι] {p M : ℝ} {l m f : ι → ℝ}
    (hp : 1 ≤ p) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, 0 < m i)
    (hM : 0 < M) (hMass : M = ∑ i, l i*m i) :
    perspective p M (∑ i, l i*f i) ≤ ∑ i, l i*perspective p (m i) (f i) := by
  let u i := l i*m i/M
  have hu i : 0 ≤ u i := div_nonneg (mul_nonneg (hl i) (hm i).le) hM.le
  have hu₁ : ∑ i, u i = 1 := by
    simp only [u, ← Finset.sum_div, ← hMass, div_self hM.ne']
  have eq_mean : (∑ i, u i*(f i/m i)) = (∑ i, l i*f i)/M := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [(hm i).ne', hM.ne']
  have j := (convex_abs_power hp).map_sum_le (t := Finset.univ) (w := u) (p := fun i ↦ f i/m i)
    (fun i _ ↦ hu i) hu₁ (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, eq_mean] at j
  have b := mul_le_mul_of_nonneg_left j hM.le
  unfold perspective
  rw [Finset.mul_sum] at b
  have same : ∑ i, M*(u i*|f i/m i|^p) = ∑ i, l i*(m i*|f i/m i|^p) := by
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [hM.ne']
  rwa [same] at b


/-- Integer powers certify both directions of each rational endpoint enclosure. -/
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


private theorem weighted_sum_swap {β T : Type*} [Fintype β] [Fintype T]
    (l : β → ℝ) (u : β → T → ℝ) :
    ∑ k, l k*(∑ i, u k i) = ∑ i, ∑ k, l k*u k i := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- A common tangent and convexity transfer a verified corner bound to a mixture. -/
theorem perspective_gap_of_vertices {β I J : Type*} [Fintype β] [Fintype I] [Fintype J]
    {p gap : ℝ} {l : β → ℝ} {c a b m f : I → ℝ} {n g : J → ℝ}
    {M F : β → I → ℝ} {N G : β → J → ℝ}
    (hp : 1 ≤ p) (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k = 1) (hc : ∀ i, 0 ≤ c i)
    (hn : ∀ j, 0 < n j) (hN : ∀ k j, 0 < N k j)
    (hm : ∀ i, m i = ∑ k, l k*M k i) (hf : ∀ i, f i = ∑ k, l k*F k i)
    (hn' : ∀ j, n j = ∑ k, l k*N k j) (hg : ∀ j, g j = ∑ k, l k*G k j)
    (lower : ∀ i, a i*m i+b i*f i ≤ perspective p (m i) (f i))
    (corners : ∀ k, gap ≤ ∑ i, c i*(a i*M k i+b i*F k i) - ∑ j, perspective p (N k j) (G k j)) :
    gap ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let avg (u : β → ℝ) := ∑ k, l k*u k
  have avg_sub (u v : β → ℝ) : avg (fun k ↦ u k-v k) = avg u-avg v := by
    simp only [avg, mul_sub, Finset.sum_sub_distrib]
  have hA i : avg (fun k ↦ c i*(a i*M k i+b i*F k i)) = c i*(a i*m i+b i*f i) := by
    rw [hm i, hf i]
    simp only [avg, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hB j : perspective p (n j) (g j) ≤ avg (fun k ↦ perspective p (N k j) (G k j)) := by
    rw [hg j]
    exact perspective_jensen hp hl (fun k ↦ hN k j) (hn j) (hn' j)
  calc
    gap = avg (fun _ ↦ gap) := by simp [avg, ← Finset.sum_mul, hl₁]
    _ ≤ avg (fun k ↦ ∑ i, c i*(a i*M k i+b i*F k i) - ∑ j, perspective p (N k j) (G k j)) := by
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (corners k) (hl k)
    _ = ∑ i, c i*(a i*m i+b i*f i) - ∑ j, avg (fun k ↦ perspective p (N k j) (G k j)) := by
      rw [avg_sub]
      congr 1
      · exact (weighted_sum_swap l (fun k i ↦ c i*(a i*M k i+b i*F k i))).trans
          (Finset.sum_congr rfl (fun i _ ↦ hA i))
      · exact weighted_sum_swap l (fun k j ↦ perspective p (N k j) (G k j))
    _ ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
      exact sub_le_sub (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (lower i) (hc i)))
        (Finset.sum_le_sum fun j _ ↦ hB j)


theorem perspective_gap_of_exponents {I J : Type*} [Fintype I] [Fintype J]
    {lo hi p : ℝ} {c m f : I → ℝ} {n g : J → ℝ}
    (hlo : (27/10:ℝ) ≤ lo) (hInt : lo < hi) (hp : p ∈ Icc lo hi)
    (hcm : ∀ i, 0 ≤ c i*m i) (hn : ∀ j, 0 ≤ n j)
    (hf : ∀ i, |f i/m i| ≤ 1) (hg : ∀ j, |g j/n j| ≤ 1) (hMass : ∑ i, c i*m i ≤ 2)
    (hL : (hi-lo)^2/50 ≤ ∑ i, c i*perspective lo (m i) (f i) - ∑ j, perspective lo (n j) (g j))
    (hU : (hi-lo)^2/50 ≤ ∑ i, c i*perspective hi (m i) (f i) - ∑ j, perspective hi (n j) (g j)) :
    0 ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let t := (p-lo)/(hi-lo)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hInt.le)
  have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr hInt)).2 (by linarith [hp.2])
  have hMix : (1-t)*lo+t*hi=p := by
    dsimp only [t]
    field_simp [ne_of_gt (sub_pos.mpr hInt)]
    ring
  have bound := exponent_lower_chord hcm hn (fun i ↦ ⟨abs_nonneg _,hf i⟩) (fun j ↦ ⟨abs_nonneg _,hg j⟩)
    hMass hlo hInt.le ht ht₁
  rw [hMix] at bound
  simp only [perspective] at hL hU ⊢
  simp only [mul_assoc] at bound
  have left := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht₁)
  have right := mul_le_mul_of_nonneg_left hU ht
  nlinarith only [bound, left, right]


theorem perspective_linear_lower {p m₀ f₀ m f a b e : ℝ}
    (hp : 2 < p) (hm₀ : 0 < m₀) (hm : 0 < m) (hf : |f| ≤ m)
    (hA : a+e ≤ (1-p)*|f₀/m₀|^p) (hB : |b-p*signedPower (p-1) (f₀/m₀)| ≤ e) :
    a*m+b*f ≤ perspective p m f := by
  have he : 0 ≤ e := (abs_nonneg _).trans hB
  have move : (b-p*signedPower (p-1) (f₀/m₀))*f≤e*m := by
    calc
      _ ≤ |(b-p*signedPower (p-1) (f₀/m₀))*f| := le_abs_self _
      _ = |b-p*signedPower (p-1) (f₀/m₀)| * |f| := abs_mul _ _
      _ ≤ _ := mul_le_mul hB hf (abs_nonneg _) he
  refine le_trans ?_ (perspective_tangent (f₀ := f₀) hp hm₀ hm)
  nlinarith only [move, mul_le_mul_of_nonneg_right hA hm.le]

theorem perspective_linear_upper {p m f lo hi a b : ℝ}
    (hp : 1 ≤ p) (hm : 0 < m) (hlo : lo ≤ f/m) (hhi : f/m ≤ hi)
    (hL : |lo|^p ≤ a+b*lo) (hU : |hi|^p ≤ a+b*hi) :
    perspective p m f ≤ a*m+b*f := by
  have limit : |f/m|^p ≤ a+b*(f/m) := by
    rcases (hlo.trans hhi).eq_or_lt with h | h
    · have hf : lo=f/m := hlo.antisymm (h ▸ hhi)
      rwa [← hf]
    let t := (f/m-lo)/(hi-lo)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h.le)
    have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr h)).2 (by linarith)
    have total : (1-t)*lo+t*hi=f/m := by
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h), hm.ne']
      ring
    have chord := (convex_abs_power hp).2 (mem_univ lo) (mem_univ hi)
      (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
    simp only [smul_eq_mul, total] at chord
    nlinarith only [chord, congrArg (fun u ↦ b*u) total, mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht₁),
      mul_le_mul_of_nonneg_left hU ht]
  have scaled := mul_le_mul_of_nonneg_left limit hm.le
  have normal : m*(a+b*(f/m))=a*m+b*f := by
    field_simp [hm.ne']
  rw [normal] at scaled
  exact scaled


abbrev Corner := Fin 2 × Fin 2 × Fin 2 × Fin 2

def cornerCoordinate {R : Type*} (lo hi : Fin 4 → R) (c : Corner) : Fin 4 → R :=
  ![if c.1=0 then lo 0 else hi 0, if c.2.1=0 then lo 1 else hi 1,
    if c.2.2.1=0 then lo 2 else hi 2, if c.2.2.2=0 then lo 3 else hi 3]

def mixedCoordinate {R : Type*} [Ring R] (lo hi t : Fin 4 → R) : Fin 4 → R :=
  fun i ↦ (1-t i)*lo i+t i*hi i

noncomputable def cornerWeight (t : Fin 4 → ℝ) (c : Corner) : ℝ :=
  (if c.1=0 then 1-t 0 else t 0)*(if c.2.1=0 then 1-t 1 else t 1)*
    (if c.2.2.1=0 then 1-t 2 else t 2)*(if c.2.2.2=0 then 1-t 3 else t 3)

theorem cornerWeight_nonnegative {t : Fin 4 → ℝ} (ht : ∀ i, t i ∈ Icc 0 1) (c : Corner) :
    0 ≤ cornerWeight t c := by
  unfold cornerWeight
  repeat' apply mul_nonneg
  all_goals split <;> first | exact sub_nonneg.mpr (ht _).2 | exact (ht _).1

theorem cornerWeight_total (t : Fin 4 → ℝ) : ∑ c, cornerWeight t c = 1 := by
  simp [cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

def lightMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]

def ray {R : Type*} [Ring R] (u : Fin 4 → R) : Fin 3 → R := ![u 2, u 2+(1-u 2)*u 3, 1]

def lightValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) (i : Fin 3) : R :=
  lightMass e u i * ray u i

theorem lightMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    lightMass e (mixedCoordinate lo hi t) i =
      ∑ c, cornerWeight t c * lightMass e (cornerCoordinate lo hi c) i := by
  fin_cases i <;>
    simp [lightMass,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring

theorem lightValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    lightValue e (mixedCoordinate lo hi t) i =
      ∑ c, cornerWeight t c * lightValue e (cornerCoordinate lo hi c) i := by
  fin_cases i <;>
    simp [lightValue,lightMass,ray,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring


def positiveProfile {R : Type*} (m : Fin 3 → R) (mean : R) : Fin 4 → R :=
  ![m 0,m 1,m 2,mean]

def pairedProfile {R : Type*} [Add R] (m : Fin 3 → R) : Fin 3 → R :=
  ![m 0+m 1,m 0+m 2,m 1+m 2]

theorem positiveProfile_mix {β : Type*} [Fintype β] {l : β → ℝ} {m : Fin 3 → ℝ}
    {M : β → Fin 3 → ℝ} {s : ℝ} {S : β → ℝ}
    (hm : ∀ i, m i=∑ k, l k*M k i) (hs : s=∑ k, l k*S k) (i : Fin 4) :
    positiveProfile m s i = ∑ k, l k*positiveProfile (M k) (S k) i := by
  fin_cases i <;> simp [positiveProfile,hm,hs]

theorem pairedProfile_mix {β : Type*} [Fintype β] {l : β → ℝ} {m : Fin 3 → ℝ}
    {M : β → Fin 3 → ℝ} (hm : ∀ i, m i=∑ k, l k*M k i) (i : Fin 3) :
    pairedProfile m i = ∑ k, l k*pairedProfile (M k) i := by
  fin_cases i <;> simp [pairedProfile,hm,mul_add,Finset.sum_add_distrib]

private theorem linear_average {β : Type*} [Fintype β] {l M F : β → ℝ} {m f a b : ℝ}
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k) :
    ∑ k, l k*(a*M k+b*F k) = a*m+b*f := by
  rw [hm,hf]
  simp only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem linear_gap_of_vertices {β I J : Type*} [Fintype β] [Fintype I] [Fintype J]
    {p gap : ℝ} {l : β → ℝ} {c a b m f : I → ℝ} {d e n g : J → ℝ}
    {M F : β → I → ℝ} {N G : β → J → ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k = 1) (hc : ∀ i, 0 ≤ c i)
    (hm : ∀ i, m i = ∑ k, l k*M k i) (hf : ∀ i, f i = ∑ k, l k*F k i)
    (hn : ∀ j, n j = ∑ k, l k*N k j) (hg : ∀ j, g j = ∑ k, l k*G k j)
    (lower : ∀ i, a i*m i+b i*f i ≤ perspective p (m i) (f i))
    (upper : ∀ j, perspective p (n j) (g j) ≤ d j*n j+e j*g j)
    (corners : ∀ k, gap ≤ (∑ i, c i*(a i*M k i+b i*F k i)) - (∑ j, (d j*N k j+e j*G k j))) :
    gap ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let A (k : β) (i : I) := c i*(a i*M k i+b i*F k i)
  let B (k : β) (j : J) := d j*N k j+e j*G k j
  have hA i : ∑ k, l k*A k i = c i*(a i*m i+b i*f i) := by
    simp only [A,← linear_average (hm i) (hf i),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hB j : ∑ k, l k*B k j = d j*n j+e j*g j := linear_average (hn j) (hg j)
  calc
    gap = ∑ k, l k*gap := by simp [← Finset.sum_mul,hl₁]
    _ ≤ ∑ k, l k*((∑ i, A k i)-(∑ j, B k j)) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (corners k) (hl k)
    _ = (∑ i, c i*(a i*m i+b i*f i))-(∑ j, (d j*n j+e j*g j)) := by
      rw [show (∑ k, l k*((∑ i, A k i)-(∑ j, B k j))) =
        (∑ k, l k*(∑ i, A k i))-(∑ k, l k*(∑ j, B k j)) by
          simp only [mul_sub,Finset.sum_sub_distrib], weighted_sum_swap l A, weighted_sum_swap l B]
      simp only [hA,hB]
    _ ≤ _ := sub_le_sub
      (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (lower i) (hc i)))
      (Finset.sum_le_sum fun j _ ↦ upper j)


theorem lightMass_total (e : ℝ) (u : Fin 4 → ℝ) : ∑ i, lightMass e u i=1 := by
  simp [lightMass,Fin.sum_univ_three]
  ring

def cubePositiveMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightMass e u) 1

def cubePositiveValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightValue e u) (∑ i, lightValue e u i)

def cubePairMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightMass e u)

def cubePairValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightValue e u)

def relativeCoeff {R : Type*} [Ring R] (c : R) : Fin 4 → R := ![1-c,1-c,1-c,1+c]

theorem cubePositiveMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 4) :
    cubePositiveMass e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePositiveMass e (cornerCoordinate lo hi k) i := by
  exact positiveProfile_mix (lightMass_mix e lo hi t) (by simp [cornerWeight_total]) i

theorem cubePositiveValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 4) :
    cubePositiveValue e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePositiveValue e (cornerCoordinate lo hi k) i := by
  apply positiveProfile_mix (lightValue_mix e lo hi t) _ i
  exact (Finset.sum_congr rfl (fun j _ ↦ lightValue_mix e lo hi t j)).trans
    (weighted_sum_swap (cornerWeight t) (fun k j ↦ lightValue e (cornerCoordinate lo hi k) j)).symm

theorem cubePairMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    cubePairMass e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePairMass e (cornerCoordinate lo hi k) i :=
  pairedProfile_mix (lightMass_mix e lo hi t) i

theorem cubePairValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    cubePairValue e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePairValue e (cornerCoordinate lo hi k) i :=
  pairedProfile_mix (lightValue_mix e lo hi t) i

private theorem average_ratio {β : Type*} [Fintype β] {l M F : β → ℝ} {m f lo hi : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k=1)
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k)
    (corners : ∀ k, 0 < M k ∧ lo*M k≤F k ∧ F k≤hi*M k) :
    0 < m ∧ lo*m≤f ∧ f≤hi*m := by
  have some : ∃ k, 0 < l k := by
    by_contra h
    push Not at h
    have zero := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) ↦ (h k).antisymm (hl k))
    simp [hl₁] at zero
  obtain ⟨k,hk⟩ := some
  constructor
  · rw [hm]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hl i) (corners i).1.le)
      ⟨k,Finset.mem_univ _,mul_pos hk (corners k).1⟩
  rw [hm,hf]
  simp only [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (corners i).2.1 (hl i)
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm hi]
    exact mul_le_mul_of_nonneg_left (corners i).2.2 (hl i)

theorem relative_coeff_total (e c : ℝ) (u : Fin 4 → ℝ) :
    ∑ i, relativeCoeff c i*cubePositiveMass e u i=2 := by
  have mass := lightMass_total e u
  rw [Fin.sum_univ_three] at mass
  simp [relativeCoeff,cubePositiveMass,positiveProfile,Fin.sum_univ_four]
  nlinarith only [mass,congrArg (fun y ↦ c*y) mass]


def NormalizedCube (e : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  (∀ k i, 0 < cubePositiveMass e (cornerCoordinate lo hi k) i ∧
    |cubePositiveValue e (cornerCoordinate lo hi k) i| ≤ cubePositiveMass e (cornerCoordinate lo hi k) i) ∧
  (∀ k j, 0 < cubePairMass e (cornerCoordinate lo hi k) j ∧
    |cubePairValue e (cornerCoordinate lo hi k) j| ≤ cubePairMass e (cornerCoordinate lo hi k) j)

private theorem normalized_average {β : Type*} [Fintype β] {l M F : β → ℝ} {m f : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k=1)
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k)
    (corners : ∀ k, 0 < M k ∧ |F k|≤M k) : 0 < m ∧ |f|≤m := by
  have h := average_ratio (lo := -1) (hi := 1) hl hl₁ hm hf fun k ↦ by
    simpa only [neg_one_mul,one_mul] using And.intro (corners k).1 (abs_le.mp (corners k).2)
  exact ⟨h.1,abs_le.mpr (by simpa only [neg_one_mul,one_mul] using h.2)⟩

private theorem normalized_cube_positive {e : ℝ} {lo hi t : Fin 4 → ℝ}
    (ht : ∀ i, t i ∈ Icc 0 1) (h : NormalizedCube e lo hi) (i : Fin 4) :
    0 < cubePositiveMass e (mixedCoordinate lo hi t) i ∧
      |cubePositiveValue e (mixedCoordinate lo hi t) i| ≤ cubePositiveMass e (mixedCoordinate lo hi t) i :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (cubePositiveMass_mix e lo hi t i) (cubePositiveValue_mix e lo hi t i) (fun k ↦ h.1 k i)

private theorem normalized_cube_pair {e : ℝ} {lo hi t : Fin 4 → ℝ}
    (ht : ∀ i, t i ∈ Icc 0 1) (h : NormalizedCube e lo hi) (j : Fin 3) :
    0 < cubePairMass e (mixedCoordinate lo hi t) j ∧
      |cubePairValue e (mixedCoordinate lo hi t) j| ≤ cubePairMass e (mixedCoordinate lo hi t) j :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (cubePairMass_mix e lo hi t j) (cubePairValue_mix e lo hi t j) (fun k ↦ h.2 k j)

noncomputable def cubeGap (p e c : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (∑ i, relativeCoeff c i*perspective p (cubePositiveMass e u i) (cubePositiveValue e u i)) -
    ∑ j, perspective p (cubePairMass e u j) (cubePairValue e u j)

def cubeAnchor {R : Type*} [Field R] (e : R) (lo hi : Fin 4 → R) (i : Fin 4) : R :=
  cubePositiveValue e (mixedCoordinate lo hi (fun _ ↦ 1/2)) i /
    cubePositiveMass e (mixedCoordinate lo hi (fun _ ↦ 1/2)) i

structure EndpointSupport (e c p gap : ℝ) (lo hi : Fin 4 → ℝ) where
  offset : Fin 4 → ℝ
  slope : Fin 4 → ℝ
  radius : Fin 4 → ℝ
  pairOffset : Fin 3 → ℝ
  pairSlope : Fin 3 → ℝ
  pairLower : Fin 3 → ℝ
  pairUpper : Fin 3 → ℝ
  offset_le : ∀ i, offset i+radius i ≤ (1-p)*|cubeAnchor e lo hi i|^p
  slope_le : ∀ i, |slope i-p*signedPower (p-1) (cubeAnchor e lo hi i)|≤radius i
  pair_lower : ∀ j, |pairLower j|^p ≤ pairOffset j+pairSlope j*pairLower j
  pair_upper : ∀ j, |pairUpper j|^p ≤ pairOffset j+pairSlope j*pairUpper j
  pair_range : ∀ k j,
    pairLower j*cubePairMass e (cornerCoordinate lo hi k) j ≤ cubePairValue e (cornerCoordinate lo hi k) j ∧
    cubePairValue e (cornerCoordinate lo hi k) j ≤ pairUpper j*cubePairMass e (cornerCoordinate lo hi k) j
  vertex_gap : ∀ k,
    gap ≤ (∑ i, relativeCoeff c i*(offset i*cubePositiveMass e (cornerCoordinate lo hi k) i+
      slope i*cubePositiveValue e (cornerCoordinate lo hi k) i)) -
      ∑ j, (pairOffset j*cubePairMass e (cornerCoordinate lo hi k) j+
        pairSlope j*cubePairValue e (cornerCoordinate lo hi k) j)

private theorem nonnegative_relativeCoeff {c : ℝ} (hc : c ∈ Icc 0 1) (i : Fin 4) :
    0 ≤ relativeCoeff c i := by
  fin_cases i <;> simp [relativeCoeff] <;> linarith [hc.1,hc.2]

theorem supported_cube_endpoint {p e c g : ℝ} {lo hi t : Fin 4 → ℝ}
    (hp : 2 < p) (hc : c ∈ Icc 0 1) (ht : ∀ i, t i ∈ Icc 0 1)
    (hn : NormalizedCube e lo hi) (h : EndpointSupport e c p g lo hi) :
    g ≤ cubeGap p e c (mixedCoordinate lo hi t) := by
  have blend := cornerWeight_nonnegative ht
  have norm := normalized_cube_positive ht hn
  have normCenter := normalized_cube_positive (t := fun _ ↦ 1/2) (fun _ ↦ by norm_num) hn
  have lower i := perspective_linear_lower hp (normCenter i).1 (norm i).1 (norm i).2
    (h.offset_le i) (h.slope_le i)
  have upper j := by
    have bound := average_ratio blend (cornerWeight_total t)
      (cubePairMass_mix e lo hi t j) (cubePairValue_mix e lo hi t j)
      (fun k ↦ ⟨(hn.2 k j).1,(h.pair_range k j).1,(h.pair_range k j).2⟩)
    exact perspective_linear_upper (by linarith : 1≤p) bound.1
      ((le_div_iff₀ bound.1).mpr bound.2.1) ((div_le_iff₀ bound.1).mpr bound.2.2)
      (h.pair_lower j) (h.pair_upper j)
  exact linear_gap_of_vertices blend (cornerWeight_total t) (nonnegative_relativeCoeff hc)
    (cubePositiveMass_mix e lo hi t) (cubePositiveValue_mix e lo hi t)
    (cubePairMass_mix e lo hi t) (cubePairValue_mix e lo hi t) lower upper h.vertex_gap

theorem supported_cube {p e c q₀ q₁ : ℝ} {lo hi t : Fin 4 → ℝ}
    (hq₀ : (27/10:ℝ)≤q₀) (hq₁ : q₀<q₁) (hp : p ∈ Icc q₀ q₁)
    (hc : c ∈ Icc 0 1) (ht : ∀ i, t i ∈ Icc 0 1) (hn : NormalizedCube e lo hi)
    (h₀ : EndpointSupport e c q₀ ((q₁-q₀)^2/50) lo hi)
    (h₁ : EndpointSupport e c q₁ ((q₁-q₀)^2/50) lo hi) :
    0 ≤ cubeGap p e c (mixedCoordinate lo hi t) := by
  have norm := normalized_cube_positive ht hn
  have normPair := normalized_cube_pair ht hn
  refine perspective_gap_of_exponents hq₀ hq₁ hp
    (fun i ↦ mul_nonneg (nonnegative_relativeCoeff hc i) (norm i).1.le) (fun j ↦ (normPair j).1.le)
    (fun i ↦ by rw [abs_div,abs_of_pos (norm i).1]; exact (div_le_one (norm i).1).2 (norm i).2)
    (fun j ↦ by rw [abs_div,abs_of_pos (normPair j).1]; exact (div_le_one (normPair j).1).2 (normPair j).2)
    (relative_coeff_total ..).le ?_ ?_
  · exact supported_cube_endpoint (by linarith) hc ht hn h₀
  · exact supported_cube_endpoint (by linarith) hc ht hn h₁


def CoveredBox (e c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ p ∈ Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
    (∀ i, u i ∈ Icc (lo i) (hi i)) → 0≤cubeGap p e c u

theorem coveredBox_of_support {e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hc : c ∈ Icc 0 1) (hInt : ∀ i, lo i<hi i) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c (27/10) (1/20000) lo hi)
    (hU : EndpointSupport e c (11/4) (1/20000) lo hi) : CoveredBox e c lo hi := by
  intro p hp u hu
  let t i := (u i-lo i)/(hi i-lo i)
  have ht : ∀ i, t i ∈ Icc 0 1 := fun i ↦ ⟨
    div_nonneg (sub_nonneg.mpr (hu i).1) (sub_nonneg.mpr (hInt i).le),
    (div_le_one (sub_pos.mpr (hInt i))).2 (sub_le_sub_right (hu i).2 _)⟩
  have same : mixedCoordinate lo hi t=u := by
    funext i
    dsimp [mixedCoordinate,t]
    field_simp [ne_of_gt (sub_pos.mpr (hInt i))]
    ring
  have gate := supported_cube (le_refl (27/10:ℝ)) (by norm_num : (27/10:ℝ)<11/4) hp hc ht h
    (by norm_num; exact hL) (by norm_num; exact hU)
  rwa [same] at gate

theorem coveredBox_split {e c midpoint : ℝ} {lo hi : Fin 4 → ℝ} (axis : Fin 4)
    (hL : CoveredBox e c lo (Function.update hi axis midpoint))
    (hU : CoveredBox e c (Function.update lo axis midpoint) hi) : CoveredBox e c lo hi := by
  intro p hp u hu
  rcases le_total (u axis) midpoint with lower | upper
  · apply hL p hp u
    intro i
    by_cases h : i=axis
    · subst i; exact ⟨(hu axis).1,by simpa using lower⟩
    · simpa [Function.update_of_ne h] using hu i
  · apply hU p hp u
    intro i
    by_cases h : i=axis
    · subst i; exact ⟨by simpa using upper,(hu axis).2⟩
    · simpa [Function.update_of_ne h] using hu i


end HlawkaDualHalfFar
end

section
open HlawkaDualHalfFar
open scoped BigOperators

namespace HlawkaDualHalfFarRational

def realVector {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (v i : ℝ)

@[simp] theorem cast_corner (lo hi : Fin 4 → ℚ) (k : Corner) :
    realVector (cornerCoordinate lo hi k)=cornerCoordinate (realVector lo) (realVector hi) k := by
  funext i
  rcases k with ⟨a,b,c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> rfl

@[simp] theorem cast_pos_mass (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((cubePositiveMass e u i : ℚ) : ℝ)=cubePositiveMass (e:ℝ) (realVector u) i := by
  fin_cases i <;> simp [cubePositiveMass,positiveProfile,lightMass,realVector]

@[simp] theorem cast_pos_value (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((cubePositiveValue e u i : ℚ) : ℝ)=cubePositiveValue (e:ℝ) (realVector u) i := by
  fin_cases i <;> simp [cubePositiveValue,positiveProfile,lightValue,lightMass,ray,realVector,Fin.sum_univ_three]

@[simp] theorem cast_pair_mass (e : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((cubePairMass e u j : ℚ) : ℝ)=cubePairMass (e:ℝ) (realVector u) j := by
  fin_cases j <;> simp [cubePairMass,pairedProfile,lightMass,realVector]

@[simp] theorem cast_pair_value (e : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((cubePairValue e u j : ℚ) : ℝ)=cubePairValue (e:ℝ) (realVector u) j := by
  fin_cases j <;> simp [cubePairValue,pairedProfile,lightValue,lightMass,ray,realVector]

@[simp] theorem cast_relative_coeff (c : ℚ) (i : Fin 4) :
    ((relativeCoeff c i : ℚ) : ℝ)=relativeCoeff (c:ℝ) i := by
  fin_cases i <;> simp [relativeCoeff]

@[simp] theorem cast_anchor (e : ℚ) (lo hi : Fin 4 → ℚ) (i : Fin 4) :
    ((cubeAnchor e lo hi i : ℚ) : ℝ)=cubeAnchor (e:ℝ) (realVector lo) (realVector hi) i := by
  unfold cubeAnchor
  simp only [Rat.cast_div,cast_pos_mass,cast_pos_value]
  have eq : realVector (mixedCoordinate lo hi (fun _ ↦ 1/2)) =
      mixedCoordinate (realVector lo) (realVector hi) (fun _ ↦ 1/2) := by
    funext k
    simp [realVector,mixedCoordinate]
  rw [eq]

def RationalCube (e : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  (∀ k i, 0<cubePositiveMass e (cornerCoordinate lo hi k) i ∧
    |cubePositiveValue e (cornerCoordinate lo hi k) i|≤cubePositiveMass e (cornerCoordinate lo hi k) i) ∧
  (∀ k j, 0<cubePairMass e (cornerCoordinate lo hi k) j ∧
    |cubePairValue e (cornerCoordinate lo hi k) j|≤cubePairMass e (cornerCoordinate lo hi k) j)

theorem normalized_of_rational {e : ℚ} {lo hi : Fin 4 → ℚ}
    (h : RationalCube e lo hi) : NormalizedCube (e:ℝ) (realVector lo) (realVector hi) := by
  constructor
  · intro k i
    have a : (0:ℝ)<((cubePositiveMass e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).1
    have b : |((cubePositiveValue e (cornerCoordinate lo hi k) i:ℚ):ℝ)|≤
        ((cubePositiveMass e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).2
    simpa only [cast_pos_mass,cast_pos_value,cast_corner] using And.intro a b
  · intro k j
    have a : (0:ℝ)<((cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).1
    have b : |((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ)|≤
        ((cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).2
    simpa only [cast_pair_mass,cast_pair_value,cast_corner] using And.intro a b

def RationalPairRange (e : ℚ) (lo hi : Fin 4 → ℚ) (pl pu : Fin 3 → ℚ) : Prop :=
  ∀ k j, pl j*cubePairMass e (cornerCoordinate lo hi k) j≤cubePairValue e (cornerCoordinate lo hi k) j ∧
    cubePairValue e (cornerCoordinate lo hi k) j≤pu j*cubePairMass e (cornerCoordinate lo hi k) j

theorem pair_range_of_rational {e : ℚ} {lo hi : Fin 4 → ℚ} {pl pu : Fin 3 → ℚ}
    (h : RationalPairRange e lo hi pl pu) (k : Corner) (j : Fin 3) :
    realVector pl j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j ∧
    cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      realVector pu j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j := by
  have a : ((pl j*cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).1
  have b : ((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((pu j*cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).2
  simpa only [Rat.cast_mul,cast_pair_mass,cast_pair_value,cast_corner,realVector] using And.intro a b

def RationalVertexGap (e c g : ℚ) (lo hi a b : Fin 4 → ℚ) (d f : Fin 3 → ℚ) : Prop :=
  ∀ k, g ≤ (∑ i, relativeCoeff c i*(a i*cubePositiveMass e (cornerCoordinate lo hi k) i+
    b i*cubePositiveValue e (cornerCoordinate lo hi k) i))-
    ∑ j, (d j*cubePairMass e (cornerCoordinate lo hi k) j+f j*cubePairValue e (cornerCoordinate lo hi k) j)

theorem vertex_gap_of_rational {e c g : ℚ} {lo hi a b : Fin 4 → ℚ} {d f : Fin 3 → ℚ}
    (h : RationalVertexGap e c g lo hi a b d f) (k : Corner) :
    (g:ℝ) ≤ (∑ i, relativeCoeff (c:ℝ) i*(realVector a i*
        cubePositiveMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i+
      realVector b i*cubePositiveValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i))-
    ∑ j, (realVector d j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j+
      realVector f j*cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j) := by
  have bound : (g:ℝ) ≤ ((∑ i, relativeCoeff c i*(a i*cubePositiveMass e (cornerCoordinate lo hi k) i+
      b i*cubePositiveValue e (cornerCoordinate lo hi k) i))-
      ∑ j, (d j*cubePairMass e (cornerCoordinate lo hi k) j+f j*cubePairValue e (cornerCoordinate lo hi k) j) : ℚ) := by
    exact_mod_cast h k
  simpa only [Rat.cast_sub,Rat.cast_sum,Rat.cast_add,Rat.cast_mul,cast_relative_coeff,
    cast_pos_mass,cast_pos_value,cast_pair_mass,cast_pair_value,cast_corner,realVector] using bound


structure PowerBounds where
  lower : ℚ
  upper : ℚ

def PowerBounds.valid (b : PowerBounds) (x : ℚ) (n d : ℕ) : Prop :=
  0≤x ∧ 0≤b.lower ∧ 0≤b.upper ∧ b.lower^d≤x^n ∧ x^n≤b.upper^d

theorem PowerBounds.sound {b : PowerBounds} {x : ℚ} {n d : ℕ} (hd : 0<d)
    (h : b.valid x n d) : (b.lower:ℝ)≤(x:ℝ)^((n:ℝ)/d) ∧ (x:ℝ)^((n:ℝ)/d)≤(b.upper:ℝ) := by
  exact power_enclosure (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2.1)
    hd (by exact_mod_cast h.2.2.2.1) (by exact_mod_cast h.2.2.2.2)

private theorem absolute_affine_bound {a b l u x r : ℝ} (h : l≤x ∧ x≤u)
    (hl : |b-a*l|≤r) (hu : |b-a*u|≤r) : |b-a*x|≤r := by
  rw [abs_le] at hl hu ⊢
  rcases le_total 0 a with ha | ha
  · have hL := mul_le_mul_of_nonneg_left h.1 ha
    have hU := mul_le_mul_of_nonneg_left h.2 ha
    exact ⟨by linarith [hu.1],by linarith [hl.2]⟩
  · have hL := mul_le_mul_of_nonpos_left h.1 ha
    have hU := mul_le_mul_of_nonpos_left h.2 ha
    exact ⟨by linarith [hl.1],by linarith [hu.2]⟩

def signedSlope (q x : ℚ) : ℚ := if 0≤x then q else -q

private theorem signedSlope_cast {q x : ℚ} {p : ℝ} (hp : (q:ℝ)=p) :
    p*HlawkaTwoPlusTwo.signedPower (p-1) (x:ℝ) = (signedSlope q x:ℝ)*|(x:ℝ)|^(p-1) := by
  by_cases hx : 0≤x
  · have hx' : 0≤(x:ℝ) := by exact_mod_cast hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx',abs_of_nonneg hx',hp]
  · have hx' : (x:ℝ)<0 := by exact_mod_cast lt_of_not_ge hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx'.not_ge,abs_of_neg hx',hp]

structure EndpointData where
  offset : Fin 4 → ℚ
  slope : Fin 4 → ℚ
  radius : Fin 4 → ℚ
  pairOffset : Fin 3 → ℚ
  pairSlope : Fin 3 → ℚ
  pairLower : Fin 3 → ℚ
  pairUpper : Fin 3 → ℚ
  anchorPowers : Fin 4 → PowerBounds
  anchorSlopes : Fin 4 → PowerBounds
  lowerPowers : Fin 3 → PowerBounds
  upperPowers : Fin 3 → PowerBounds

def EndpointData.valid (d : EndpointData) (n den : ℕ) (e c g : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  let q : ℚ := (n:ℚ)/den
  (∀ i,
    let x := cubeAnchor e lo hi i
    let a := signedSlope q x
    (d.anchorPowers i).valid |x| n den ∧ (d.anchorSlopes i).valid |x| (n-den) den ∧
    d.offset i+d.radius i≤(1-q)*(d.anchorPowers i).upper ∧
    |d.slope i-a*(d.anchorSlopes i).lower|≤d.radius i ∧
    |d.slope i-a*(d.anchorSlopes i).upper|≤d.radius i) ∧
  (∀ j,
    (d.lowerPowers j).valid |d.pairLower j| n den ∧ (d.upperPowers j).valid |d.pairUpper j| n den ∧
    (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j ∧
    (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j) ∧
  RationalPairRange e lo hi d.pairLower d.pairUpper ∧
  RationalVertexGap e c g lo hi d.offset d.slope d.pairOffset d.pairSlope

noncomputable def EndpointData.sound {d : EndpointData} {n den : ℕ} {e c g : ℚ} {lo hi : Fin 4 → ℚ}
    (hden : 0<den) (hn : den≤n) (h : d.valid n den e c g lo hi) :
    EndpointSupport (e:ℝ) (c:ℝ) ((n:ℝ)/den) (g:ℝ) (realVector lo) (realVector hi) := by
  let q : ℚ := (n:ℚ)/den
  let p : ℝ := (n:ℝ)/den
  have hden' : (0:ℝ)<den := by exact_mod_cast hden
  have hp : 1≤p := (le_div_iff₀ hden').2 (by simpa only [one_mul] using (show (den:ℝ)≤n by exact_mod_cast hn))
  have hq : (q:ℝ)=p := by simp [q,p]
  have exponent : ((↑(n-den) : ℝ)/den)=p-1 := by
    rw [Nat.cast_sub hn]
    dsimp [p]
    field_simp [hden'.ne']
  refine {
    offset := realVector d.offset, slope := realVector d.slope, radius := realVector d.radius,
    pairOffset := realVector d.pairOffset, pairSlope := realVector d.pairSlope,
    pairLower := realVector d.pairLower, pairUpper := realVector d.pairUpper,
    offset_le := ?_, slope_le := ?_, pair_lower := ?_, pair_upper := ?_,
    pair_range := pair_range_of_rational h.2.2.1,
    vertex_gap := vertex_gap_of_rational h.2.2.2 }
  · intro i
    have fits := h.1 i
    have power := (PowerBounds.sound hden fits.1).2
    simp only [Rat.cast_abs,cast_anchor] at power
    have offset : ((d.offset i+d.radius i:ℚ):ℝ)≤(((1-q)*(d.anchorPowers i).upper:ℚ):ℝ) := by
      exact_mod_cast fits.2.2.1
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,hq] at offset
    exact offset.trans (mul_le_mul_of_nonpos_left power (sub_nonpos.mpr hp))
  · intro i
    have fits := h.1 i
    let a := signedSlope q (cubeAnchor e lo hi i)
    have power := PowerBounds.sound hden fits.2.1
    simp only [Rat.cast_abs,cast_anchor,exponent] at power
    have lower : |((d.slope i-a*(d.anchorSlopes i).lower:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.1
    have upper : |((d.slope i-a*(d.anchorSlopes i).upper:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.2
    simp only [Rat.cast_sub,Rat.cast_mul] at lower upper
    have form := signedSlope_cast (x := cubeAnchor e lo hi i) hq
    rw [cast_anchor] at form
    change |(d.slope i:ℝ)-p*HlawkaTwoPlusTwo.signedPower (p-1)
      (cubeAnchor (e:ℝ) (realVector lo) (realVector hi) i)|≤(d.radius i:ℝ)
    rw [form]
    exact absolute_affine_bound power lower upper
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j := fits.2.2.1
    exact power.trans (by change ((d.lowerPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairLower j:ℝ); exact_mod_cast cap)
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.2.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j := fits.2.2.2
    exact power.trans (by change ((d.upperPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairUpper j:ℝ); exact_mod_cast cap)


inductive CertificateTree where
  | cell (lower upper : EndpointData)
  | split (axis : Fin 4) (midpoint : ℚ) (lower upper : CertificateTree)

def CertificateTree.valid (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Prop
  | .cell eL eU => (∀ i, lo i<hi i) ∧ RationalCube e lo hi ∧
      eL.valid 27 10 e c (1/20000) lo hi ∧ eU.valid 11 4 e c (1/20000) lo hi
  | .split axis midpoint eL eU =>
      CertificateTree.valid e c lo (Function.update hi axis midpoint) eL ∧
      CertificateTree.valid e c (Function.update lo axis midpoint) hi eU

instance (e : ℚ) (lo hi : Fin 4 → ℚ) : Decidable (RationalCube e lo hi) := by
  unfold RationalCube
  infer_instance

instance (d : EndpointData) (n den : ℕ) (e c g : ℚ) (lo hi : Fin 4 → ℚ) :
    Decidable (d.valid n den e c g lo hi) := by
  unfold EndpointData.valid PowerBounds.valid RationalPairRange RationalVertexGap
  infer_instance

private def decideTree (e c : ℚ) (lo hi : Fin 4 → ℚ) (tree : CertificateTree) :
    Decidable (tree.valid e c lo hi) :=
  match tree with
  | .cell lower upper => by
      change Decidable ((∀ i, lo i<hi i) ∧ RationalCube e lo hi ∧
        lower.valid 27 10 e c (1/20000) lo hi ∧ upper.valid 11 4 e c (1/20000) lo hi)
      infer_instance
  | .split axis midpoint lower upper => by
      change Decidable (lower.valid e c lo (Function.update hi axis midpoint) ∧
        upper.valid e c (Function.update lo axis midpoint) hi)
      letI := decideTree e c lo (Function.update hi axis midpoint) lower
      letI := decideTree e c (Function.update lo axis midpoint) hi upper
      infer_instance
termination_by structural tree

instance (e c : ℚ) (lo hi : Fin 4 → ℚ) (tree : CertificateTree) : Decidable (tree.valid e c lo hi) :=
  decideTree e c lo hi tree

@[simp] theorem realVector_update {n : ℕ} (m : Fin n → ℚ) (axis : Fin n) (v : ℚ) :
    realVector (Function.update m axis v)=Function.update (realVector m) axis (v:ℝ) := by
  funext i
  by_cases h : i=axis
  · subst i; simp [realVector]
  · simp [realVector,Function.update_of_ne h]

theorem CertificateTree.sound {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Set.Icc 0 1) (h : tree.valid e c lo hi) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    rcases h with ⟨positive,norm,checkLow,checkHigh⟩
    have low := EndpointData.sound (by decide : 0<10) (by decide : 10≤27) checkLow
    have high := EndpointData.sound (by decide : 0<4) (by decide : 4≤11) checkHigh
    have error : (((1/20000:ℚ):ℝ))=(1/20000:ℝ) := by norm_num
    rw [error] at low high
    exact coveredBox_of_support hc (fun i ↦ Rat.cast_lt.mpr (positive i))
      (normalized_of_rational norm) low high
  | split axis midpoint lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := h
    apply coveredBox_split axis (midpoint := (midpoint:ℝ))
    · simpa only [realVector_update] using ihL hL
    · simpa only [realVector_update] using ihU hU


theorem covered_rational_split {e c midpoint : ℚ} {lo hi : Fin 4 → ℚ} (axis : Fin 4)
    (hL : CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector (Function.update hi axis midpoint)))
    (hU : CoveredBox (e:ℝ) (c:ℝ) (realVector (Function.update lo axis midpoint)) (realVector hi)) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  apply coveredBox_split axis (midpoint := (midpoint:ℝ))
  · simpa only [realVector_update] using hL
  · simpa only [realVector_update] using hU


def CertificateTree.check (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Bool
  | .cell lower upper =>
      decide (∀ i, lo i<hi i) && decide (RationalCube e lo hi) &&
        decide (lower.valid 27 10 e c (1/20000) lo hi) && decide (upper.valid 11 4 e c (1/20000) lo hi)
  | .split axis midpoint lower upper =>
      CertificateTree.check e c lo (Function.update hi axis midpoint) lower &&
      CertificateTree.check e c (Function.update lo axis midpoint) hi upper

theorem CertificateTree.valid_of_check {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (h : tree.check e c lo hi=true) : tree.valid e c lo hi := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    simpa [CertificateTree.check,CertificateTree.valid,Bool.and_eq_true_iff,and_assoc] using h
  | split axis midpoint lower upper ihL ihU =>
    have both := Bool.and_eq_true_iff.mp h
    exact ⟨ihL both.1,ihU both.2⟩

theorem CertificateTree.sound_checked {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Set.Icc 0 1) (h : tree.check e c lo hi=true) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) :=
  CertificateTree.sound hc (CertificateTree.valid_of_check h)


end HlawkaDualHalfFarRational
end

section
namespace HlawkaHalfFarEta12CoverPart002
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (1/4 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/8 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 3 (3/4 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 1 (1/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-86743492986823/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (228492006975729/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(7054411226439/130000000000000 : ℚ), (-19038103591499939/38810000000000000 : ℚ), (-3511180642747013/3205000000000000 : ℚ)]
          pairSlope := ![(-184311674237/507812500000 : ℚ), (3113051568080157/2425625000000000 : ℚ), (41413439633071/20031250000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (41/81 : ℚ), (61/80 : ℚ)]
          pairUpper := ![(35/256 : ℚ), (137/176 : ℚ), (665/704 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2551279205493/10000000000000 : ℚ),(1275639602747/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4231333462513/10000000000000 : ℚ),(2115666731257/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(397692014713/2500000000000 : ℚ),(1590768058853/10000000000000 : ℚ)⟩, ⟨(4808920413377/10000000000000 : ℚ),(2404460206689/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩, ⟨(5084653095979/10000000000000 : ℚ),(254232654799/500000000000 : ℚ)⟩, ⟨(4286889280919/5000000000000 : ℚ),(8573778561839/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-34825716620279/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (90764071692481/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6855170377351/130000000000000 : ℚ), (-3834452851097259/7762000000000000 : ℚ), (-7172199484484921/6410000000000000 : ℚ)]
          pairSlope := ![(-180252024359/507812500000 : ℚ), (1552050972601173/1212812500000000 : ℚ), (41857409127281/20031250000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (41/81 : ℚ), (61/80 : ℚ)]
          pairUpper := ![(35/256 : ℚ), (137/176 : ℚ), (665/704 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2487551187161/10000000000000 : ℚ),(1243775593581/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(825127924477/2000000000000 : ℚ),(2062819811193/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(9609522797/62500000000 : ℚ),(1537523647521/10000000000000 : ℚ)⟩, ⟨(2372081390461/5000000000000 : ℚ),(4744162780923/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩, ⟨(2510682107263/5000000000000 : ℚ),(5021364214527/10000000000000 : ℚ)⟩, ⟨(8549381792493/10000000000000 : ℚ),(4274690896247/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-68337067778317/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (196631738389557/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2937511336586507/46235000000000000 : ℚ), (-1827334306920753/4392500000000000 : ℚ), (-196284035709/222167968750 : ℚ)]
          pairSlope := ![(-5705124676407/28896875000000 : ℚ), (64350903320509/54906250000000 : ℚ), (46619640634303/25593750000000 : ℚ)]
          pairLower := ![(-20/39 : ℚ), (17/37 : ℚ), (27/40 : ℚ)]
          pairUpper := ![(73/320 : ℚ), (121/160 : ℚ), (639/704 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251239219773/1250000000000 : ℚ),(401982751637/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(728265697739/2000000000000 : ℚ),(455166061087/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(1224806359723/10000000000000 : ℚ),(306201589931/2500000000000 : ℚ)⟩, ⟨(3460351263287/10000000000000 : ℚ),(432543907911/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(184955300031/10000000000000 : ℚ),(2889926563/156250000000 : ℚ)⟩, ⟨(4703233566237/10000000000000 : ℚ),(2351616783119/5000000000000 : ℚ)⟩, ⟨(384925020593/500000000000 : ℚ),(7698500411861/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-27315008305323/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (15552793781987/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(56366447316937/924700000000000 : ℚ), (-1835252009771773/4392500000000000 : ℚ), (-204516090588911/227500000000000 : ℚ)]
          pairSlope := ![(-55454585389671/288968750000000 : ℚ), (64008085214813/54906250000000 : ℚ), (46951184996111/25593750000000 : ℚ)]
          pairLower := ![(-20/39 : ℚ), (17/37 : ℚ), (27/40 : ℚ)]
          pairUpper := ![(73/320 : ℚ), (121/160 : ℚ), (639/704 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1951072021807/10000000000000 : ℚ),(121942001363/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1767362929771/5000000000000 : ℚ),(3534725859543/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(1178093588923/10000000000000 : ℚ),(294523397231/2500000000000 : ℚ)⟩, ⟨(3393011841219/10000000000000 : ℚ),(169650592061/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(17178111801/1000000000000 : ℚ),(171781118011/10000000000000 : ℚ)⟩, ⟨(4637990087021/10000000000000 : ℚ),(2318995043511/5000000000000 : ℚ)⟩, ⟨(95766267329/125000000000 : ℚ),(7661301386321/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (1/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-122464613966649/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (283904959253409/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(3453857407547/70000000000000 : ℚ), (-5481988079771607/8225000000000000 : ℚ), (-6366149548338859/5292500000000000 : ℚ)]
          pairSlope := ![(1057665193/109375000000 : ℚ), (393587600844141/257031250000000 : ℚ), (1806929203079/826953125000 : ℚ)]
          pairLower := ![(-41/128 : ℚ), (97/162 : ℚ), (1033/1280 : ℚ)]
          pairUpper := ![(43/128 : ℚ), (73/88 : ℚ), (337/352 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1800950205391/5000000000000 : ℚ),(3601900410783/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5257499245433/10000000000000 : ℚ),(2628749622717/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(2503762573433/10000000000000 : ℚ),(1251881286717/5000000000000 : ℚ)⟩, ⟨(5605365678911/10000000000000 : ℚ),(87583838733/156250000000 : ℚ)⟩]
          upperPowers := ![⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(6037657979441/10000000000000 : ℚ),(3018828989721/5000000000000 : ℚ)⟩, ⟨(8890691502691/10000000000000 : ℚ),(2222672875673/2500000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-49482013174381/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (113498343724623/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(19600750213967/420000000000000 : ℚ), (-792796303968217/1175000000000000 : ℚ), (-13025259286573643/10585000000000000 : ℚ)]
          pairSlope := ![(30566477173/3281250000000 : ℚ), (28170985256073/18359375000000 : ℚ), (3658330279703/1653906250000 : ℚ)]
          pairLower := ![(-41/128 : ℚ), (97/162 : ℚ), (1033/1280 : ℚ)]
          pairUpper := ![(43/128 : ℚ), (73/88 : ℚ), (337/352 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1767214756227/5000000000000 : ℚ),(706885902491/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2579507811923/5000000000000 : ℚ),(5159015623847/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(2440371695657/10000000000000 : ℚ),(1220185847829/5000000000000 : ℚ)⟩, ⟨(5545599062911/10000000000000 : ℚ),(43324992679/78125000000 : ℚ)⟩]
          upperPowers := ![⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(5981505644793/10000000000000 : ℚ),(2990752822397/5000000000000 : ℚ)⟩, ⟨(8871353862641/10000000000000 : ℚ),(4435676931321/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-103916943884789/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (256014826135389/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(5325909620197/122000000000000 : ℚ), (-17721834200639/29800000000000 : ℚ), (-4628515779314449/4530000000000000 : ℚ)]
          pairSlope := ![(2073768795207/19062500000000 : ℚ), (66794628847107/46562500000000 : ℚ), (42089656150729/21234375000000 : ℚ)]
          pairLower := ![(-11/48 : ℚ), (83/148 : ℚ), (471/640 : ℚ)]
          pairUpper := ![(13/32 : ℚ), (13/16 : ℚ), (327/352 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(764095175623/2500000000000 : ℚ),(3056380702493/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4741015298803/10000000000000 : ℚ),(1185253824701/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(93622215323/5000000000000 : ℚ),(187244430647/10000000000000 : ℚ)⟩, ⟨(419598776829/2000000000000 : ℚ),(1048996942073/5000000000000 : ℚ)⟩, ⟨(4369890146467/10000000000000 : ℚ),(1092472536617/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4098111261903/5000000000000 : ℚ),(8196222523807/10000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-41860295447793/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (102037742626831/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(12629888566883/305000000000000 : ℚ), (-179056428932137/298000000000000 : ℚ), (-1573800546229143/1510000000000000 : ℚ)]
          pairSlope := ![(39951876579/381250000000 : ℚ), (66810226507981/46562500000000 : ℚ), (4721051420327/2359375000000 : ℚ)]
          pairLower := ![(-11/48 : ℚ), (83/148 : ℚ), (471/640 : ℚ)]
          pairUpper := ![(13/32 : ℚ), (13/16 : ℚ), (327/352 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(747505275853/2500000000000 : ℚ),(2990021103413/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(463807921031/1000000000000 : ℚ),(4638079210311/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(34789363021/2000000000000 : ℚ),(86973407553/5000000000000 : ℚ)⟩, ⟨(1019095868751/5000000000000 : ℚ),(2038191737503/10000000000000 : ℚ)⟩, ⟨(4303408428773/10000000000000 : ℚ),(2151704214387/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(4083043431793/5000000000000 : ℚ),(8166086863587/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-117330515285117/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (276351670707669/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(48953902277361/530000000000000 : ℚ), (-19038103591499939/38810000000000000 : ℚ), (-1704168861903/1187500000000 : ℚ)]
          pairSlope := ![(-282873966393/8281250000000 : ℚ), (3113051568080157/2425625000000000 : ℚ), (2891668861903/1187500000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (41/81 : ℚ), (141/160 : ℚ)]
          pairUpper := ![(25/64 : ℚ), (137/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107840547137/312500000000 : ℚ),(690179501677/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5117623531623/10000000000000 : ℚ),(639702941453/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(397692014713/2500000000000 : ℚ),(1590768058853/10000000000000 : ℚ)⟩, ⟨(444270696131/625000000000 : ℚ),(7108331138097/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(5084653095979/10000000000000 : ℚ),(254232654799/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-47369988897011/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (110391135809603/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(46851732910511/530000000000000 : ℚ), (-3834452851097259/7762000000000000 : ℚ), (-174895676933/118750000000 : ℚ)]
          pairSlope := ![(-275704333921/8281250000000 : ℚ), (1552050972601173/1212812500000000 : ℚ), (293645676933/118750000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (41/81 : ℚ), (141/160 : ℚ)]
          pairUpper := ![(25/64 : ℚ), (137/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3383570635499/10000000000000 : ℚ),(6767141271/20000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1254444725109/2500000000000 : ℚ),(5017778900437/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9609522797/62500000000 : ℚ),(1537523647521/10000000000000 : ℚ)⟩, ⟨(7063543230669/10000000000000 : ℚ),(706354323067/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(2510682107263/5000000000000 : ℚ),(5021364214527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-168014154850167/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (346452200301429/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(44240309789707/1420000000000000 : ℚ), (-8457242134561827/10805000000000000 : ℚ), (-614093989037/412597656250 : ℚ)]
            pairSlope := ![(12538350272917/44375000000000 : ℚ), (564350162311089/337656250000000 : ℚ), (1026691645287/412597656250 : ℚ)]
            pairLower := ![(-23/224 : ℚ), (109/161 : ℚ), (1623/1792 : ℚ)]
            pairUpper := ![(17/32 : ℚ), (73/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4941592789709/10000000000000 : ℚ),(494159278971/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6415781487063/10000000000000 : ℚ),(801972685883/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5357171089/2500000000000 : ℚ),(21428684357/10000000000000 : ℚ)⟩, ⟨(3488363062169/10000000000000 : ℚ),(348836306217/1000000000000 : ℚ)⟩, ⟨(7653276239343/10000000000000 : ℚ),(478329764959/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(6037657979441/10000000000000 : ℚ),(3018828989721/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-68285085866659/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (139316679351971/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(42668132802429/1420000000000000 : ℚ), (-8583857708972127/10805000000000000 : ℚ), (-194041998561/126953125000 : ℚ)]
            pairSlope := ![(12159481647509/44375000000000 : ℚ), (566834315547577/337656250000000 : ℚ), (320995123561/126953125000 : ℚ)]
            pairLower := ![(-23/224 : ℚ), (109/161 : ℚ), (1623/1792 : ℚ)]
            pairUpper := ![(17/32 : ℚ), (73/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4877506133331/10000000000000 : ℚ),(1219376533333/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(316628816709/500000000000 : ℚ),(6332576334181/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19123593283/10000000000000 : ℚ),(4780898321/2500000000000 : ℚ)⟩, ⟨(3420989256097/10000000000000 : ℚ),(1710494628049/5000000000000 : ℚ)⟩, ⟨(7615464796403/10000000000000 : ℚ),(1903866199101/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(5981505644793/10000000000000 : ℚ),(2990752822397/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-27298355491977/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (60793329695931/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(15237039826999/429257812500000 : ℚ), (-731009213371/1210937500000 : ℚ), (-357858247729/241210937500 : ℚ)]
            pairSlope := ![(70030867584499/429257812500000 : ℚ), (22108407082839/15500000000000 : ℚ), (599069185229/241210937500 : ℚ)]
            pairLower := ![(-43/256 : ℚ), (97/162 : ℚ), (2313/2560 : ℚ)]
            pairUpper := ![(31/71 : ℚ), (17/22 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(501808005367/1250000000000 : ℚ),(4014464042937/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2814506004441/5000000000000 : ℚ),(5629012008883/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(2503762573433/10000000000000 : ℚ),(1251881286717/5000000000000 : ℚ)⟩, ⟨(7603723259083/10000000000000 : ℚ),(1900930814771/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1067281623551/10000000000000 : ℚ),(2084534421/19531250000 : ℚ)⟩, ⟨(4985065276333/10000000000000 : ℚ),(2492532638167/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-55260572243573/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (121762799856687/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(618936813219053/18315000000000000 : ℚ), (-1890542433376299/3100000000000000 : ℚ), (-58796388457/38593750000 : ℚ)]
            pairSlope := ![(11240931323051/71542968750000 : ℚ), (2210429591561367/1550000000000000 : ℚ), (97390138457/38593750000 : ℚ)]
            pairLower := ![(-43/256 : ℚ), (97/162 : ℚ), (2313/2560 : ℚ)]
            pairUpper := ![(31/71 : ℚ), (17/22 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1973591865841/5000000000000 : ℚ),(3947183731683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2767336360379/5000000000000 : ℚ),(5534672720759/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(2440371695657/10000000000000 : ℚ),(1220185847829/5000000000000 : ℚ)⟩, ⟨(3782623269287/5000000000000 : ℚ),(302609861543/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(40958513869/400000000000 : ℚ),(511981423363/5000000000000 : ℚ)⟩, ⟨(2460606494047/5000000000000 : ℚ),(984242597619/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-109517602683479/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (264617850593943/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(153700181485991/2032500000000000 : ℚ), (-1827334306920753/4392500000000000 : ℚ), (-1089873815659/812500000000 : ℚ)]
          pairSlope := ![(8812286727673/50812500000000 : ℚ), (64350903320509/54906250000000 : ℚ), (1902373815659/812500000000 : ℚ)]
          pairLower := ![(-7/26 : ℚ), (17/37 : ℚ), (67/80 : ℚ)]
          pairUpper := ![(41/80 : ℚ), (121/160 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3221105961277/10000000000000 : ℚ),(1610552980639/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2450165283277/5000000000000 : ℚ),(980066113311/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(289292162907/10000000000000 : ℚ),(72323040727/2500000000000 : ℚ)⟩, ⟨(1224806359723/10000000000000 : ℚ),(306201589931/2500000000000 : ℚ)⟩, ⟨(6195252368681/10000000000000 : ℚ),(3097626184341/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1645028582549/10000000000000 : ℚ),(32900571651/200000000000 : ℚ)⟩, ⟨(4703233566237/10000000000000 : ℚ),(2351616783119/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-44159284593407/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (105569153736409/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(117973724550973/1626000000000000 : ℚ), (-1835252009771773/4392500000000000 : ℚ), (-2234436268047/1625000000000 : ℚ)]
          pairSlope := ![(8580225910009/50812500000000 : ℚ), (64008085214813/54906250000000 : ℚ), (3859436268047/1625000000000 : ℚ)]
          pairLower := ![(-7/26 : ℚ), (17/37 : ℚ), (67/80 : ℚ)]
          pairUpper := ![(41/80 : ℚ), (121/160 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3154234613813/10000000000000 : ℚ),(1577117306907/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4798597897109/10000000000000 : ℚ),(479859789711/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(67730286361/2500000000000 : ℚ),(54184229089/2000000000000 : ℚ)⟩, ⟨(1178093588923/10000000000000 : ℚ),(294523397231/2500000000000 : ℚ)⟩, ⟨(383785233247/625000000000 : ℚ),(6140563731953/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(159095590083/1000000000000 : ℚ),(1590955900831/10000000000000 : ℚ)⟩, ⟨(4637990087021/10000000000000 : ℚ),(2318995043511/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-144408321624419/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (314950916728143/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2828361741803/210000000000000 : ℚ), (-17721834200639/29800000000000 : ℚ), (-71419716587/50781250000 : ℚ)]
          pairSlope := ![(562047045037/1312500000000 : ℚ), (66794628847107/46562500000000 : ℚ), (122200966587/50781250000 : ℚ)]
          pairLower := ![(-1/32 : ℚ), (83/148 : ℚ), (1111/1280 : ℚ)]
          pairUpper := ![(5/8 : ℚ), (13/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4247303577187/10000000000000 : ℚ),(1061825894297/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2916212191927/5000000000000 : ℚ),(1166484876771/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(419598776829/2000000000000 : ℚ),(1048996942073/5000000000000 : ℚ)⟩, ⟨(6822774868737/10000000000000 : ℚ),(3411387434369/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-11705353775463/16000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (126294665536479/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(920107980109/70000000000000 : ℚ), (-179056428932137/298000000000000 : ℚ), (-238130891629/165039062500 : ℚ)]
          pairSlope := ![(457513569581/1093750000000 : ℚ), (66810226507981/46562500000000 : ℚ), (403169954129/165039062500 : ℚ)]
          pairLower := ![(-1/32 : ℚ), (83/148 : ℚ), (1111/1280 : ℚ)]
          pairUpper := ![(5/8 : ℚ), (13/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(836096698247/2000000000000 : ℚ),(1045120872809/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2870333307647/5000000000000 : ℚ),(1148133323059/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1019095868751/5000000000000 : ℚ),(2038191737503/10000000000000 : ℚ)⟩, ⟨(6774640366967/10000000000000 : ℚ),(846830045871/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 3 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-5/8 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (-5/8 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-42107104425567/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (144957904252281/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-9495097552567/535000000000000 : ℚ), (-1135830740854617/5657500000000000 : ℚ), (-321640125341481/302500000000000 : ℚ)]
          pairSlope := ![(-954127701157/1671875000000 : ℚ), (1096253465621523/1414375000000000 : ℚ), (3839670971003/1890625000000 : ℚ)]
          pairLower := ![(-7/10 : ℚ), (13/41 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(-1/32 : ℚ), (111/176 : ℚ), (601/640 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1238444247809/10000000000000 : ℚ),(123844424781/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2684405634301/10000000000000 : ℚ),(1342202817151/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(763474794417/2000000000000 : ℚ),(1908686986043/5000000000000 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(720158097521/2500000000000 : ℚ),(576126478017/2000000000000 : ℚ)⟩, ⟨(4219346083499/5000000000000 : ℚ),(8438692166999/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-16680378914903/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (11363241431487/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-18668203248733/1070000000000000 : ℚ), (-17607172947977/88398437500000 : ℚ), (-1313320122091359/1210000000000000 : ℚ)]
          pairSlope := ![(-937293376589/1671875000000 : ℚ), (538989130270173/707187500000000 : ℚ), (484857940619/236328125000 : ℚ)]
          pairLower := ![(-7/10 : ℚ), (13/41 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(-1/32 : ℚ), (111/176 : ℚ), (601/640 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1191455636777/10000000000000 : ℚ),(595727818389/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322819358849/1250000000000 : ℚ),(2582554870793/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(468737417597/1250000000000 : ℚ),(3749899340777/10000000000000 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(2814999714717/10000000000000 : ℚ),(1407499857359/5000000000000 : ℚ)⟩, ⟨(131440709763/156250000000 : ℚ),(8412205424833/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-61378633477431/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (183775766930559/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(22520986781099/430000000000000 : ℚ), (-1135830740854617/5657500000000000 : ℚ), (-1776966636423/1250000000000 : ℚ)]
          pairSlope := ![(-5733989034951/21500000000000 : ℚ), (1096253465621523/1414375000000000 : ℚ), (3026966636423/1250000000000 : ℚ)]
          pairLower := ![(-11/20 : ℚ), (13/41 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(1/6 : ℚ), (111/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(361050785161/2000000000000 : ℚ),(902626962903/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1701627471579/5000000000000 : ℚ),(3403254943159/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1990578282919/10000000000000 : ℚ),(49764457073/250000000000 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩, ⟨(720158097521/2500000000000 : ℚ),(576126478017/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-24484910703971/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (72535290634873/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(339229199651/6718750000000 : ℚ), (-17607172947977/88398437500000 : ℚ), (-911683753763/625000000000 : ℚ)]
          pairSlope := ![(-278924867121/1075000000000 : ℚ), (538989130270173/707187500000000 : ℚ), (1536683753763/625000000000 : ℚ)]
          pairLower := ![(-11/20 : ℚ), (13/41 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(1/6 : ℚ), (111/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1748922193139/10000000000000 : ℚ),(87446109657/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3297058665221/10000000000000 : ℚ),(1648529332611/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1931956733587/10000000000000 : ℚ),(482989183397/2500000000000 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩, ⟨(2814999714717/10000000000000 : ℚ),(1407499857359/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-32086215418249/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (24431626394793/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(125683763463493/4950000000000000 : ℚ), (-190841740687887/1291250000000000 : ℚ), (-125693520748103/145520000000000 : ℚ)]
          pairSlope := ![(-30032465243591/77343750000000 : ℚ), (1717333885426257/2582500000000000 : ℚ), (12772530350967/7105468750000 : ℚ)]
          pairLower := ![(-14/23 : ℚ), (5/19 : ℚ), (2/3 : ℚ)]
          pairUpper := ![(47/736 : ℚ), (97/162 : ℚ), (2313/2560 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(471856109091/5000000000000 : ℚ),(943712218183/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2262187629147/10000000000000 : ℚ),(565546907287/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1308731463237/5000000000000 : ℚ),(104698517059/400000000000 : ℚ)⟩, ⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(1673106571047/5000000000000 : ℚ),(669242628419/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(148605241/250000000000 : ℚ),(5944209641/10000000000000 : ℚ)⟩, ⟨(2503762573433/10000000000000 : ℚ),(1251881286717/5000000000000 : ℚ)⟩, ⟨(7603723259083/10000000000000 : ℚ),(1900930814771/2500000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-12646873113389/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (47639462370863/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(40775172452099/1650000000000000 : ℚ), (-94234853470403/645625000000000 : ℚ), (-15980682008464033/18190000000000000 : ℚ)]
          pairSlope := ![(-19535525924441/51562500000000 : ℚ), (1682070056641413/2582500000000000 : ℚ), (6429283498083/3552734375000 : ℚ)]
          pairLower := ![(-14/23 : ℚ), (5/19 : ℚ), (2/3 : ℚ)]
          pairUpper := ![(47/736 : ℚ), (97/162 : ℚ), (2313/2560 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(451674039763/5000000000000 : ℚ),(903348079527/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1082715053883/5000000000000 : ℚ),(2165430107767/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(255329237959/1000000000000 : ℚ),(2553292379591/10000000000000 : ℚ)⟩, ⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(819764384963/2500000000000 : ℚ),(3279057539853/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5180302489/10000000000000 : ℚ),(518030249/1000000000000 : ℚ)⟩, ⟨(2440371695657/10000000000000 : ℚ),(1220185847829/5000000000000 : ℚ)⟩, ⟨(3782623269287/5000000000000 : ℚ),(302609861543/400000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-56885644950171/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (175186775185299/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1934046439603/32500000000000 : ℚ), (-190841740687887/1291250000000000 : ℚ), (-6662847770149/5000000000000 : ℚ)]
          pairSlope := ![(-636634388713/8125000000000 : ℚ), (1717333885426257/2582500000000000 : ℚ), (11662847770149/5000000000000 : ℚ)]
          pairLower := ![(-19/46 : ℚ), (5/19 : ℚ), (5/6 : ℚ)]
          pairUpper := ![(27/92 : ℚ), (97/162 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(334621440883/2000000000000 : ℚ),(26142300069/156250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(811049885117/2500000000000 : ℚ),(3244199540469/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(918731436547/10000000000000 : ℚ),(229682859137/2500000000000 : ℚ)⟩, ⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(764048009577/1250000000000 : ℚ),(6112384076617/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(365136315927/10000000000000 : ℚ),(45642039491/1250000000000 : ℚ)⟩, ⟨(2503762573433/10000000000000 : ℚ),(1251881286717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-22660663173229/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (69047991447259/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(18391589913451/325000000000000 : ℚ), (-94234853470403/645625000000000 : ℚ), (-6829251052219/5000000000000 : ℚ)]
          pairSlope := ![(-769885398163/10156250000000 : ℚ), (1682070056641413/2582500000000000 : ℚ), (11829251052219/5000000000000 : ℚ)]
          pairLower := ![(-19/46 : ℚ), (5/19 : ℚ), (5/6 : ℚ)]
          pairUpper := ![(27/92 : ℚ), (97/162 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(809309399043/5000000000000 : ℚ),(1618618798087/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(392318133223/1250000000000 : ℚ),(627709013157/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(878998968629/10000000000000 : ℚ),(87899896863/1000000000000 : ℚ)⟩, ⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(3028458157963/5000000000000 : ℚ),(6056916315927/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(343426517733/10000000000000 : ℚ),(171713258867/5000000000000 : ℚ)⟩, ⟨(2440371695657/10000000000000 : ℚ),(1220185847829/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-85937882281483/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (227153582224461/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3913419591619/125000000000000 : ℚ), (-1263692144388697/2789000000000000 : ℚ), (-2176450946508227/1835000000000000 : ℚ)]
            pairSlope := ![(-647356429629/7812500000000 : ℚ), (2090836585115333/1743125000000000 : ℚ), (2484170878281/1146875000000 : ℚ)]
            pairLower := ![(-17/48 : ℚ), (85/163 : ℚ), (1951/2432 : ℚ)]
            pairUpper := ![(43/208 : ℚ), (63/88 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2527584772983/10000000000000 : ℚ),(315948096623/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4206547818971/10000000000000 : ℚ),(1051636954743/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(606541815427/10000000000000 : ℚ),(151635453857/2500000000000 : ℚ)⟩, ⟨(1723949610109/10000000000000 : ℚ),(172394961011/1000000000000 : ℚ)⟩, ⟨(344725177657/625000000000 : ℚ),(5515602842513/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(141773096719/10000000000000 : ℚ),(1772163709/125000000000 : ℚ)⟩, ⟨(4056171121671/10000000000000 : ℚ),(507021390209/1250000000000 : ℚ)⟩, ⟨(8784248734987/10000000000000 : ℚ),(2196062183747/2500000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-6899263891847/16000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (90216818176023/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(103243847485447/3500000000000000 : ℚ), (-2540238884473763/5578000000000000 : ℚ), (-1112978317423657/917500000000000 : ℚ)]
            pairSlope := ![(-17348666487477/218750000000000 : ℚ), (208008171667769/174312500000000 : ℚ), (31426242556717/14335937500000 : ℚ)]
            pairLower := ![(-17/48 : ℚ), (85/163 : ℚ), (1951/2432 : ℚ)]
            pairUpper := ![(43/208 : ℚ), (63/88 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(492804563703/2000000000000 : ℚ),(616005704629/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2050382231273/5000000000000 : ℚ),(4100764462547/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2249474973/39062500000 : ℚ),(575865593089/10000000000000 : ℚ)⟩, ⟨(417182557591/2500000000000 : ℚ),(333746046073/2000000000000 : ℚ)⟩, ⟨(5455162244673/10000000000000 : ℚ),(2727581122337/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(26205598169/2000000000000 : ℚ),(65513995423/5000000000000 : ℚ)⟩, ⟨(249309702189/625000000000 : ℚ),(159558209401/400000000000 : ℚ)⟩, ⟨(8763187776959/10000000000000 : ℚ),(27384961803/31250000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-2637545621137/8000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (192257842486491/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(129826426211903/4890000000000000 : ℚ), (-63426704842981/193000000000000 : ℚ), (-12885905991401/11000000000000 : ℚ)]
            pairSlope := ![(-3804305554033/30562500000000 : ℚ), (239053169335299/241250000000000 : ℚ), (62815111375037/29218750000000 : ℚ)]
            pairLower := ![(-61/160 : ℚ), (73/164 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(43/272 : ℚ), (29/44 : ℚ), (289/304 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(969685890123/5000000000000 : ℚ),(1939371780247/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111260325513/312500000000 : ℚ),(3560330416417/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(740059437643/10000000000000 : ℚ),(185014859411/2500000000000 : ℚ)⟩, ⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8588924837/1250000000000 : ℚ),(68711398697/10000000000000 : ℚ)⟩, ⟨(3244534285783/10000000000000 : ℚ),(405566785723/1250000000000 : ℚ)⟩, ⟨(8722992512613/10000000000000 : ℚ),(4361496256307/5000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-1053556030409/3200000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (75983890036153/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(73644452003017/2934000000000000 : ℚ), (-1238095673691/3769531250000 : ℚ), (-2395652388273/2000000000000 : ℚ)]
            pairSlope := ![(-10923629057737/91687500000000 : ℚ), (473069170944337/482500000000000 : ℚ), (361125957707/166015625000 : ℚ)]
            pairLower := ![(-61/160 : ℚ), (73/164 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(43/272 : ℚ), (29/44 : ℚ), (289/304 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18813500543/100000000000 : ℚ),(1881350054301/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3453813183461/10000000000000 : ℚ),(1726906591731/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(28208960669/400000000000 : ℚ),(352612008363/5000000000000 : ℚ)⟩, ⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15664400391/2500000000000 : ℚ),(12531520313/2000000000000 : ℚ)⟩, ⟨(1588801489203/5000000000000 : ℚ),(3177602978407/10000000000000 : ℚ)⟩, ⟨(4350475397349/5000000000000 : ℚ),(8700950794699/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-21795618808563/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (263796335258697/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(35101306473791/1030000000000000 : ℚ), (-1263692144388697/2789000000000000 : ℚ), (-27776332155399/18789062500000 : ℚ)]
            pairSlope := ![(2584513323561/32187500000000 : ℚ), (2090836585115333/1743125000000000 : ℚ), (46565394655399/18789062500000 : ℚ)]
            pairLower := ![(-7/32 : ℚ), (85/163 : ℚ), (4383/4864 : ℚ)]
            pairUpper := ![(14/39 : ℚ), (63/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3205238060081/10000000000000 : ℚ),(1602619030041/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977023463921/2000000000000 : ℚ),(2442558659803/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1723949610109/10000000000000 : ℚ),(172394961011/1000000000000 : ℚ)⟩, ⟨(3774594877489/5000000000000 : ℚ),(7549189754979/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15725746337/250000000000 : ℚ),(629029853481/10000000000000 : ℚ)⟩, ⟨(4056171121671/10000000000000 : ℚ),(507021390209/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-43937727533879/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (105231786536371/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(33102880346693/1030000000000000 : ℚ), (-2540238884473763/5578000000000000 : ℚ), (-7130291866777/4697265625000 : ℚ)]
            pairSlope := ![(1083616570413/14082031250000 : ℚ), (208008171667769/174312500000000 : ℚ), (11827557491777/4697265625000 : ℚ)]
            pairLower := ![(-7/32 : ℚ), (85/163 : ℚ), (4383/4864 : ℚ)]
            pairUpper := ![(14/39 : ℚ), (63/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3138409109561/10000000000000 : ℚ),(1569204554781/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(239163151219/500000000000 : ℚ),(4783263024381/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(417182557591/2500000000000 : ℚ),(333746046073/2000000000000 : ℚ)⟩, ⟨(7509987896467/10000000000000 : ℚ),(1877496974117/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(298809522233/5000000000000 : ℚ),(597619044467/10000000000000 : ℚ)⟩, ⟨(249309702189/625000000000 : ℚ),(159558209401/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-85245761617641/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (225999992060667/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(936772911015461/30110000000000000 : ℚ), (-63426704842981/193000000000000 : ℚ), (-46734014361/31738281250 : ℚ)]
            pairSlope := ![(28078509391/1470214843750 : ℚ), (239053169335299/241250000000000 : ℚ), (78472295611/31738281250 : ℚ)]
            pairLower := ![(-83/320 : ℚ), (73/164 : ℚ), (115/128 : ℚ)]
            pairUpper := ![(5/17 : ℚ), (29/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(250722828287/1000000000000 : ℚ),(2507228282871/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52314812977/125000000000 : ℚ),(4185185038161/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(130790413339/5000000000000 : ℚ),(261580826679/10000000000000 : ℚ)⟩, ⟨(1124328792787/10000000000000 : ℚ),(281082198197/2500000000000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(7345763123/200000000000 : ℚ),(367288156151/10000000000000 : ℚ)⟩, ⟨(3244534285783/10000000000000 : ℚ),(405566785723/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-34213371617191/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (89745215676193/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(54919043991663/1881875000000000 : ℚ), (-1238095673691/3769531250000 : ℚ), (-307096713647/203125000000 : ℚ)]
            pairSlope := ![(429142926061/23523437500000 : ℚ), (473069170944337/482500000000000 : ℚ), (510221713647/203125000000 : ℚ)]
            pairLower := ![(-83/320 : ℚ), (73/164 : ℚ), (115/128 : ℚ)]
            pairUpper := ![(5/17 : ℚ), (29/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2443812258369/10000000000000 : ℚ),(244381225837/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4079327985281/10000000000000 : ℚ),(2039663992641/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(48902640479/2000000000000 : ℚ),(61128300599/2500000000000 : ℚ)⟩, ⟨(67483453627/625000000000 : ℚ),(1079735258033/10000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(345488008527/10000000000000 : ℚ),(21593000533/625000000000 : ℚ)⟩, ⟨(1588801489203/5000000000000 : ℚ),(3177602978407/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-63687553515011/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (188098717857543/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(820841381201/22500000000000 : ℚ), (-11004402908323091/35710000000000000 : ℚ), (-379239921409759/377500000000000 : ℚ)]
          pairSlope := ![(-87517764991/5625000000000 : ℚ), (2186512300934361/2231875000000000 : ℚ), (5787186811359/2949218750000 : ℚ)]
          pairLower := ![(-113/368 : ℚ), (61/152 : ℚ), (35/48 : ℚ)]
          pairUpper := ![(103/368 : ℚ), (56/81 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74926533547/400000000000 : ℚ),(468290834669/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1741654794977/5000000000000 : ℚ),(696661917991/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(103148447481/2500000000000 : ℚ),(16503751597/400000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(80317726179/2500000000000 : ℚ),(321270904717/10000000000000 : ℚ)⟩, ⟨(1845729809167/5000000000000 : ℚ),(738291923667/2000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-25423355106111/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (74292322437773/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(37062627952211/1080000000000000 : ℚ), (-10993741515700393/35710000000000000 : ℚ), (-1546941725448441/1510000000000000 : ℚ)]
          pairSlope := ![(-1006107035887/67500000000000 : ℚ), (865503044480079/892750000000000 : ℚ), (2336193888381/1179687500000 : ℚ)]
          pairLower := ![(-113/368 : ℚ), (61/152 : ℚ), (35/48 : ℚ)]
          pairUpper := ![(103/368 : ℚ), (56/81 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1815953936149/10000000000000 : ℚ),(36319078723/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3376923747171/10000000000000 : ℚ),(844230936793/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(972353601/25000000000 : ℚ),(388941440401/10000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(150726936031/5000000000000 : ℚ),(301453872063/10000000000000 : ℚ)⟩, ⟨(905989743219/2500000000000 : ℚ),(3623958972877/10000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-18374717612727/40000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (47381918555151/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(150567893250663/4450000000000000 : ℚ), (-11004402908323091/35710000000000000 : ℚ), (-2842007214029/2031250000000 : ℚ)]
          pairSlope := ![(13180942663053/69531250000000 : ℚ), (2186512300934361/2231875000000000 : ℚ), (4873257214029/2031250000000 : ℚ)]
          pairLower := ![(-109/736 : ℚ), (61/152 : ℚ), (83/96 : ℚ)]
          pairUpper := ![(21/46 : ℚ), (56/81 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2702164354811/10000000000000 : ℚ),(675541088703/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(548401835129/1250000000000 : ℚ),(4387214681033/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14401955159/2500000000000 : ℚ),(57607820637/10000000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(6751161857313/10000000000000 : ℚ),(3375580928657/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(601888373929/5000000000000 : ℚ),(1203776747859/10000000000000 : ℚ)⟩, ⟨(1845729809167/5000000000000 : ℚ),(738291923667/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-36924611971433/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (94207984155043/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(143760260256877/4450000000000000 : ℚ), (-10993741515700393/35710000000000000 : ℚ), (-112131374863/78125000000 : ℚ)]
          pairSlope := ![(25418073224189/139062500000000 : ℚ), (865503044480079/892750000000000 : ℚ), (190256374863/78125000000 : ℚ)]
          pairLower := ![(-109/736 : ℚ), (61/152 : ℚ), (83/96 : ℚ)]
          pairUpper := ![(21/46 : ℚ), (56/81 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(329684035459/1250000000000 : ℚ),(2637472283673/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1070545274489/2500000000000 : ℚ),(4282181097957/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(52361114261/10000000000000 : ℚ),(26180557131/5000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(6702222835707/10000000000000 : ℚ),(1675555708927/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(36171710397/312500000000 : ℚ),(231498946541/2000000000000 : ℚ)⟩, ⟨(905989743219/2500000000000 : ℚ),(3623958972877/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-9137651400897/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (152602544887029/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2954654740451997/39535000000000000 : ℚ), (-50171409636669/190000000000000 : ℚ), (-739500804528791/1305000000000000 : ℚ)]
          pairSlope := ![(-87477555852869/1235468750000000 : ℚ), (2248336114653/2375000000000 : ℚ), (58770702309737/40781250000000 : ℚ)]
          pairLower := ![(-10/23 : ℚ), (1/3 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(149/448 : ℚ), (35/48 : ℚ), (613/704 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(335943066209/2500000000000 : ℚ),(1343772264837/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2825973053463/10000000000000 : ℚ),(353246631683/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1055200146301/10000000000000 : ℚ),(527600073151/5000000000000 : ℚ)⟩, ⟨(16092467249/312500000000 : ℚ),(514958951969/10000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(63982661259/1250000000000 : ℚ),(511861290073/10000000000000 : ℚ)⟩, ⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩, ⟨(1720430408937/2500000000000 : ℚ),(6881721635749/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-18126401342501/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (59903000998049/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(563899627544423/7907000000000000 : ℚ), (-50066234686489/190000000000000 : ℚ), (-249071590416437/435000000000000 : ℚ)]
          pairSlope := ![(-42480633251637/617734375000000 : ℚ), (2780976387147/2968750000000 : ℚ), (19608420455921/13593750000000 : ℚ)]
          pairLower := ![(-10/23 : ℚ), (1/3 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(149/448 : ℚ), (35/48 : ℚ), (613/704 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(647371476517/5000000000000 : ℚ),(258948590607/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2722863681729/10000000000000 : ℚ),(272286368173/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1012158323649/10000000000000 : ℚ),(20243166473/200000000000 : ℚ)⟩, ⟨(121858704903/2500000000000 : ℚ),(487434819613/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(96889718763/2000000000000 : ℚ),(60556074227/1250000000000 : ℚ)⟩, ⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩, ⟨(3417129963593/5000000000000 : ℚ),(6834259927187/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-15917346059141/40000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (216433872140607/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(11071275786107/262578125000000 : ℚ), (-88557361259/200000000000 : ℚ), (-44408301948073/60000000000000 : ℚ)]
          pairSlope := ![(6802551472661/32822265625000 : ℚ), (96214533459/78125000000 : ℚ), (622037277587/375000000000 : ℚ)]
          pairLower := ![(-61/368 : ℚ), (11/24 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(109/224 : ℚ), (19/24 : ℚ), (317/352 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1170393092583/5000000000000 : ℚ),(2340786185167/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(400803466927/1000000000000 : ℚ),(4008034669271/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(78091082687/10000000000000 : ℚ),(1220173167/156250000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1430151002719/10000000000000 : ℚ),(8938443767/62500000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩, ⟨(7536935811311/10000000000000 : ℚ),(471058488207/625000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-31901514045699/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (85837224029579/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1357094099684219/33610000000000000 : ℚ), (-35627534735699/80000000000000 : ℚ), (-135180676860499/180000000000000 : ℚ)]
          pairSlope := ![(210617121651503/1050312500000000 : ℚ), (12269698621299/10000000000000 : ℚ), (9373838191201/5625000000000 : ℚ)]
          pairLower := ![(-61/368 : ℚ), (11/24 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(109/224 : ℚ), (19/24 : ℚ), (317/352 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2278679574691/10000000000000 : ℚ),(569669893673/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60963937521/156250000000 : ℚ),(780338400269/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4461239741/625000000000 : ℚ),(71379835857/10000000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(1379560715679/10000000000000 : ℚ),(8622254473/62500000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩, ⟨(1499514405197/2000000000000 : ℚ),(3748786012993/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-20112626555301/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (91033700748399/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(85512136880229/1510000000000000 : ℚ), (-2385854596963/43000000000000 : ℚ), (-1328412055979309/2355000000000000 : ℚ)]
          pairSlope := ![(-11510895977191/47187500000000 : ℚ), (12712874911303/26875000000000 : ℚ), (660480544007/459960937500 : ℚ)]
          pairLower := ![(-7/13 : ℚ), (1/8 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(3/16 : ℚ), (83/148 : ℚ), (1111/1280 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29577391993/500000000000 : ℚ),(591547839861/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(842904636559/5000000000000 : ℚ),(1685809273119/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(939913010273/5000000000000 : ℚ),(1879826020547/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(419598776829/2000000000000 : ℚ),(1048996942073/5000000000000 : ℚ)⟩, ⟨(6822774868737/10000000000000 : ℚ),(3411387434369/5000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-1571835075613/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (7039149461553/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2057455856063/37750000000000 : ℚ), (-2798416263797/51600000000000 : ℚ), (-1342129226949413/2355000000000000 : ℚ)]
          pairSlope := ![(-5597667758163/23593750000000 : ℚ), (37098868093717/80625000000000 : ℚ), (2644065736607/1839843750000 : ℚ)]
          pairLower := ![(-7/13 : ℚ), (1/8 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(3/16 : ℚ), (83/148 : ℚ), (1111/1280 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28068483493/500000000000 : ℚ),(561369669861/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1599806695807/10000000000000 : ℚ),(12498489811/78125000000 : ℚ)⟩]
          lowerPowers := ![⟨(1822532960167/10000000000000 : ℚ),(227816620021/1250000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1019095868751/5000000000000 : ℚ),(2038191737503/10000000000000 : ℚ)⟩, ⟨(6774640366967/10000000000000 : ℚ),(846830045871/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-1929806295491/8000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (157925395729521/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(66437717301/1562500000000 : ℚ), (-2212715732341/11503906250000 : ℚ), (-143844144069559/195000000000000 : ℚ)]
          pairSlope := ![(470926693021/6250000000000 : ℚ), (9049662606783/11503906250000 : ℚ), (2520673318333/1523437500000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (37/128 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (49/74 : ℚ), (115/128 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1418975217271/10000000000000 : ℚ),(177371902159/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2924544365361/10000000000000 : ℚ),(1462272182681/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(657103481907/2000000000000 : ℚ),(12834052381/39062500000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-19160139907367/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (62054992097593/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2010683217883/50000000000000 : ℚ), (-3373103780381363/17670000000000000 : ℚ), (-14594513527327/19500000000000 : ℚ)]
          pairSlope := ![(452914436139/6250000000000 : ℚ), (106896177815633/138046875000000 : ℚ), (202572882221/121875000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (37/128 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (49/74 : ℚ), (115/128 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1368581421953/10000000000000 : ℚ),(684290710977/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2820681458981/10000000000000 : ℚ),(1410340729491/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1609244357941/5000000000000 : ℚ),(3218488715883/10000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-98426171344653/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (247412199775959/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1338233828248807/20710000000000000 : ℚ), (-50171409636669/190000000000000 : ℚ), (-725244701001/625000000000 : ℚ)]
          pairSlope := ![(248452047131687/647187500000000 : ℚ), (2248336114653/2375000000000 : ℚ), (1350244701001/625000000000 : ℚ)]
          pairLower := ![(-7/46 : ℚ), (1/3 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(73/112 : ℚ), (35/48 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(361860924061/1250000000000 : ℚ),(2894887392489/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2290853701629/5000000000000 : ℚ),(4581707403259/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1937173789/312500000000 : ℚ),(61989561249/10000000000000 : ℚ)⟩, ⟨(16092467249/312500000000 : ℚ),(514958951969/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1574175197591/5000000000000 : ℚ),(3148350395183/10000000000000 : ℚ)⟩, ⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-39608639635933/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (98509983850509/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1628438007721/25887500000000 : ℚ), (-50066234686489/190000000000000 : ℚ), (-2966658100119/2500000000000 : ℚ)]
          pairSlope := ![(487067679765793/1294375000000000 : ℚ), (2780976387147/2968750000000 : ℚ), (5466658100119/2500000000000 : ℚ)]
          pairLower := ![(-7/46 : ℚ), (1/3 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(73/112 : ℚ), (35/48 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1414594272711/5000000000000 : ℚ),(2829188545423/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4477726538659/10000000000000 : ℚ),(223886326933/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(56420323623/10000000000000 : ℚ),(7052540453/1250000000000 : ℚ)⟩, ⟨(121858704903/2500000000000 : ℚ),(487434819613/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩, ⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 1 (3/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-27461151689889/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (305106741487467/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-182885749507/5000000000000 : ℚ), (-2285522525533561/4450000000000000 : ℚ), (-185822377537/139648437500 : ℚ)]
            pairSlope := ![(36380686379/62500000000 : ℚ), (734803463099787/556250000000000 : ℚ), (325470815037/139648437500 : ℚ)]
            pairLower := ![(47/736 : ℚ), (69/134 : ℚ), (2131/2560 : ℚ)]
            pairUpper := ![(11/16 : ℚ), (19/24 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1009601165069/2500000000000 : ℚ),(4038404660277/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141253121059/250000000000 : ℚ),(5650124842361/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(148605241/250000000000 : ℚ),(5944209641/10000000000000 : ℚ)⟩, ⟨(833066352587/5000000000000 : ℚ),(66645308207/400000000000 : ℚ)⟩, ⟨(1218870043911/2000000000000 : ℚ),(1523587554889/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-55596244937517/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (122232955902651/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-165103762795807/4590000000000000 : ℚ), (-2303583984248493/4450000000000000 : ℚ), (-1142751536093/837890625000 : ℚ)]
            pairSlope := ![(81959042504053/143437500000000 : ℚ), (733312885479531/556250000000000 : ℚ), (1980642161093/837890625000 : ℚ)]
            pairLower := ![(47/736 : ℚ), (69/134 : ℚ), (2131/2560 : ℚ)]
            pairUpper := ![(11/16 : ℚ), (19/24 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1985580176339/5000000000000 : ℚ),(3971160352679/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(138901086253/250000000000 : ℚ),(5556043450121/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5180302489/10000000000000 : ℚ),(518030249/1000000000000 : ℚ)⟩, ⟨(805873376617/5000000000000 : ℚ),(322349350647/2000000000000 : ℚ)⟩, ⟨(6038715677813/10000000000000 : ℚ),(3019357838907/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-130427249641657/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (11815665843987/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1293299290003167/14206000000000000 : ℚ), (-124513289225681/295000000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
            pairSlope := ![(79124747721649/110984375000000 : ℚ), (5468402293467/4609375000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
            pairLower := ![(227/1696 : ℚ), (11/24 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(41/56 : ℚ), (49/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1918047788847/5000000000000 : ℚ),(767219115539/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170944239641/312500000000 : ℚ),(5470215668513/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(21917450247/5000000000000 : ℚ),(8766980099/2000000000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2154659976437/5000000000000 : ℚ),(34474559623/80000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-52760840258851/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (23645656381941/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-799628444518787/8878750000000000 : ℚ), (-250193497793401/590000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
            pairSlope := ![(389830240166059/554921875000000 : ℚ), (5441480613669/4609375000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
            pairLower := ![(227/1696 : ℚ), (11/24 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(41/56 : ℚ), (49/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3768631447059/10000000000000 : ℚ),(188431572353/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5374012814077/10000000000000 : ℚ),(2687006407039/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1585659803/400000000000 : ℚ),(9910373769/2500000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4242662952391/10000000000000 : ℚ),(530332869049/1250000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-10108803793201/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (162622485368631/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(176131723733257/2390000000000000 : ℚ), (-2385854596963/43000000000000 : ℚ), (-725244701001/625000000000 : ℚ)]
          pairSlope := ![(6254392056081/59750000000000 : ℚ), (12712874911303/26875000000000 : ℚ), (1350244701001/625000000000 : ℚ)]
          pairLower := ![(-4/13 : ℚ), (1/8 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(11/24 : ℚ), (83/148 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(371647198279/2500000000000 : ℚ),(1486588793117/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1505763753413/5000000000000 : ℚ),(3011527506827/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(207436382291/5000000000000 : ℚ),(414872764583/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩, ⟨(419598776829/2000000000000 : ℚ),(1048996942073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-20090423478227/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (63955767660323/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(21033483096349/298750000000000 : ℚ), (-2798416263797/51600000000000 : ℚ), (-2966658100119/2500000000000 : ℚ)]
          pairSlope := ![(6076514807727/59750000000000 : ℚ), (37098868093717/80625000000000 : ℚ), (5466658100119/2500000000000 : ℚ)]
          pairLower := ![(-4/13 : ℚ), (1/8 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(11/24 : ℚ), (83/148 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1435030248443/10000000000000 : ℚ),(358757562111/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(726770087049/2500000000000 : ℚ),(2907080348197/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(391129666167/10000000000000 : ℚ),(48891208271/1250000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩, ⟨(1019095868751/5000000000000 : ℚ),(2038191737503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 1 (3/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-87245122178833/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (229323077639649/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(97149067624349/5010000000000000 : ℚ), (-40220715529111/165000000000000 : ℚ), (-3369515908783/2539062500000 : ℚ)]
            pairSlope := ![(47169509701081/156562500000000 : ℚ), (14261121849383/16500000000000 : ℚ), (5908578408783/2539062500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (7/20 : ℚ), (319/384 : ℚ)]
            pairUpper := ![(28/53 : ℚ), (49/74 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1283016502629/5000000000000 : ℚ),(2566033005259/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4246723659993/10000000000000 : ℚ),(2123361829997/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(6060947727477/10000000000000 : ℚ),(3030473863739/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(44639759421/250000000000 : ℚ),(1785590376841/10000000000000 : ℚ)⟩, ⟨(657103481907/2000000000000 : ℚ),(12834052381/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-35030850832149/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (91103926360293/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(93852135196901/5010000000000000 : ℚ), (-26688090480807/110000000000000 : ℚ), (-3453427136827/2539062500000 : ℚ)]
            pairSlope := ![(914058461339/3131250000000 : ℚ), (1025617971051/1203125000000 : ℚ), (5992489636827/2539062500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (7/20 : ℚ), (319/384 : ℚ)]
            pairUpper := ![(28/53 : ℚ), (49/74 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1251101815433/5000000000000 : ℚ),(2502203630867/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4141087561831/10000000000000 : ℚ),(517635945229/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(6005006908781/10000000000000 : ℚ),(3002503454391/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4323803547/25000000000 : ℚ),(1729521418801/10000000000000 : ℚ)⟩, ⟨(1609244357941/5000000000000 : ℚ),(3218488715883/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-16553255763439/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (221838526293687/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-34987710040501/16090000000000000 : ℚ), (-1285194473884109/7242500000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
            pairSlope := ![(25374834250239/62851562500000 : ℚ), (10398905993581/14145507812500 : ℚ), (4583065980809/2031250000000 : ℚ)]
            pairLower := ![(5/928 : ℚ), (37/128 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(7/12 : ℚ), (42/67 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2434302318151/10000000000000 : ℚ),(304287789769/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(410812085729/1000000000000 : ℚ),(4108120857291/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(749617/1000000000000 : ℚ),(7496171/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩, ⟨(566762506703/2000000000000 : ℚ),(708453133379/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-33200078714961/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (88044545833299/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-851496605087/402250000000000 : ℚ), (-2546004901618259/14485000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
            pairSlope := ![(24700136036331/62851562500000 : ℚ), (40853309451177/56582031250000 : ℚ), (4644215971429/2031250000000 : ℚ)]
            pairLower := ![(5/928 : ℚ), (37/128 : ℚ), (51/64 : ℚ)]
            pairUpper := ![(7/12 : ℚ), (42/67 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592858548481/2500000000000 : ℚ),(94857367757/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1000506202651/2500000000000 : ℚ),(800404962121/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5773119/10000000000000 : ℚ),(18041/31250000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩, ⟨(2768406378297/10000000000000 : ℚ),(1384203189149/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell11Data) reserveBounds (by decide +kernel)

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,1/2] : Fin 4 → ℝ) i) ((![1/4,1/2,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![0,0,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/4,1/2,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/4,1/2,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart002
end

section
namespace HlawkaHalfFarEta12CoverPart016
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 1 (1/2 : ℚ)) 0 (1/4 : ℚ)) 1 (1/4 : ℚ)) 2 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/8 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (1/8 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/8 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 1 (1/16 : ℚ)
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-138613963694073/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (61386766749549/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(563886171639/25000000000000 : ℚ), (-104848905999072411/109730000000000000 : ℚ), (-102037881185229/95000000000000 : ℚ)]
            pairSlope := ![(-7047653039/1562500000000 : ℚ), (6459630439260053/3429062500000000 : ℚ), (3025100321639/1484375000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (257/337 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(27/112 : ℚ), (301/352 : ℚ), (653/704 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2038440642559/5000000000000 : ℚ),(4076881285119/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5683959884217/10000000000000 : ℚ),(2841979942109/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(601351936233/1250000000000 : ℚ),(962163097973/2000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(214680946823/10000000000000 : ℚ),(26835118353/1250000000000 : ℚ)⟩, ⟨(6553364839543/10000000000000 : ℚ),(819170604943/1250000000000 : ℚ)⟩, ⟨(8162428870743/10000000000000 : ℚ),(1020303608843/1250000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-56135804900641/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (122986527091879/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2312909532599/110000000000000 : ℚ), (-53397644329661017/54865000000000000 : ℚ), (-1250058727320511/1140000000000000 : ℚ)]
            pairSlope := ![(-29442506933/6875000000000 : ℚ), (6510274569471211/3429062500000000 : ℚ), (36673686468133/17812500000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (257/337 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(27/112 : ℚ), (301/352 : ℚ), (653/704 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1002425087511/2500000000000 : ℚ),(801940070009/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2795148342997/5000000000000 : ℚ),(1118059337199/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(949213393281/2000000000000 : ℚ),(2373033483203/5000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(3251139036139/5000000000000 : ℚ),(6502278072279/10000000000000 : ℚ)⟩, ⟨(8131795265681/10000000000000 : ℚ),(4065897632841/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-23257939144119/40000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (274805606689137/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(163531783785931/9165000000000000 : ℚ), (-504892039443553/636250000000000 : ℚ), (-98173242524891/93125000000000 : ℚ)]
            pairSlope := ![(-13380891288329/572812500000000 : ℚ), (1067501054142523/636250000000000 : ℚ), (5864613068517/2910156250000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (119/169 : ℚ), (97/128 : ℚ)]
            pairUpper := ![(817/4064 : ℚ), (71/88 : ℚ), (207/224 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3420285168251/10000000000000 : ℚ),(855071292063/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1017798543293/2000000000000 : ℚ),(2544496358233/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(3878668769439/10000000000000 : ℚ),(24241679809/62500000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(13146936479/1000000000000 : ℚ),(131469364791/10000000000000 : ℚ)⟩, ⟨(560137084713/1000000000000 : ℚ),(5601370847131/10000000000000 : ℚ)⟩, ⟨(8080724180383/10000000000000 : ℚ),(252522630637/312500000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-46942031138139/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (109755434786151/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(101270031995147/6110000000000000 : ℚ), (-2050058823815361/2545000000000000 : ℚ), (-40077163572573/37250000000000 : ℚ)]
            pairSlope := ![(-4217896129723/190937500000000 : ℚ), (1072233310715281/636250000000000 : ℚ), (11845776537483/5820312500000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (119/169 : ℚ), (97/128 : ℚ)]
            pairUpper := ![(817/4064 : ℚ), (71/88 : ℚ), (207/224 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3353002224151/10000000000000 : ℚ),(419125278019/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(498888339937/1000000000000 : ℚ),(4988883399371/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(3811234807213/10000000000000 : ℚ),(1905617403607/5000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(121335527473/10000000000000 : ℚ),(60667763737/5000000000000 : ℚ)⟩, ⟨(554157366259/1000000000000 : ℚ),(5541573662591/10000000000000 : ℚ)⟩, ⟨(1609779510211/2000000000000 : ℚ),(503056096941/625000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-121770649064607/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (282890950490493/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(17455931330163/665000000000000 : ℚ), (-2307685119580013/2490000000000000 : ℚ), (-9374099828837/10000000000000 : ℚ)]
            pairSlope := ![(26667013769/2597656250000 : ℚ), (1797972366547/972656250000 : ℚ), (15560785734263/8281250000000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (121/161 : ℚ), (159/224 : ℚ)]
            pairUpper := ![(69/256 : ℚ), (95/112 : ℚ), (159/176 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3581489678369/10000000000000 : ℚ),(358148967837/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5238721305379/10000000000000 : ℚ),(261936065269/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2312387637621/5000000000000 : ℚ),(4624775275243/10000000000000 : ℚ)⟩, ⟨(3870816909/9765625000 : ℚ),(3963716514817/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(3205790055781/5000000000000 : ℚ),(6411580111563/10000000000000 : ℚ)⟩, ⟨(3800651395179/5000000000000 : ℚ),(7601302790359/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-49196438067151/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (113081066633227/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(32639211915333/1330000000000000 : ℚ), (-2349216087953213/2490000000000000 : ℚ), (-28641569777699/30000000000000 : ℚ)]
            pairSlope := ![(10156519757/1039062500000 : ℚ), (144885729432857/77812500000000 : ℚ), (17644670643677/9316406250000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (121/161 : ℚ), (159/224 : ℚ)]
            pairUpper := ![(69/256 : ℚ), (95/112 : ℚ), (159/176 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3514031290509/10000000000000 : ℚ),(351403129051/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5019578597/9765625000 : ℚ),(5140048483329/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(2279599817949/5000000000000 : ℚ),(4559199635899/10000000000000 : ℚ)⟩, ⟨(1948184329879/5000000000000 : ℚ),(3896368659759/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(1589755590443/2500000000000 : ℚ),(6359022361773/10000000000000 : ℚ)⟩, ⟨(3781396864287/5000000000000 : ℚ),(302511749143/400000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-102181426419637/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (253314325289223/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(114963789196439/5445000000000000 : ℚ), (-22261562276909933/29170000000000000 : ℚ), (-29085962115681/31562500000000 : ℚ)]
            pairSlope := ![(-109301049329/10634765625000 : ℚ), (47774884797697203/29170000000000000 : ℚ), (366936256697/197265625000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (56/81 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(521/2272 : ℚ), (269/337 : ℚ), (461/512 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(751334017791/2500000000000 : ℚ),(601067214233/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2345503011937/5000000000000 : ℚ),(37528048191/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1845729809167/5000000000000 : ℚ),(738291923667/2000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(187568268749/10000000000000 : ℚ),(30010923/1600000000 : ℚ)⟩, ⟨(5441647726833/10000000000000 : ℚ),(2720823863417/5000000000000 : ℚ)⟩, ⟨(7532924313577/10000000000000 : ℚ),(3766462156789/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-41148350672391/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (100929942103177/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(42820331612869/2178000000000000 : ℚ), (-22581605508245591/29170000000000000 : ℚ), (-947653221910797/1010000000000000 : ℚ)]
            pairSlope := ![(-3316952301053/340312500000000 : ℚ), (1918120143144537/1166800000000000 : ℚ), (1848695758739/986328125000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (56/81 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(521/2272 : ℚ), (269/337 : ℚ), (461/512 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2939167905169/10000000000000 : ℚ),(293916790517/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4587724641053/10000000000000 : ℚ),(2293862320527/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(905989743219/2500000000000 : ℚ),(3623958972877/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(174253231077/10000000000000 : ℚ),(87126615539/5000000000000 : ℚ)⟩, ⟨(5380672295901/10000000000000 : ℚ),(2690336147951/5000000000000 : ℚ)⟩, ⟨(374675380023/500000000000 : ℚ),(7493507600461/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (1/16 : ℚ)
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-32771381037391/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (13641189349347/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(741410678661/70000000000000 : ℚ), (-25853416963998349/24455000000000000 : ℚ), (-1521532214073903/1310000000000000 : ℚ)]
            pairSlope := ![(175537131963/1093750000000 : ℚ), (3066274559421513/1528437500000000 : ℚ), (546483355209/255859375000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (269/337 : ℚ), (205/256 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (155/176 : ℚ), (331/352 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4819320740791/10000000000000 : ℚ),(602415092599/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(789420679939/1250000000000 : ℚ),(6315365439513/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(5441647726833/10000000000000 : ℚ),(2720823863417/5000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(7095963647751/10000000000000 : ℚ),(886995455969/1250000000000 : ℚ)⟩, ⟨(4234873052413/5000000000000 : ℚ),(8469746104827/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-66564585782909/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (137072563267387/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(351591090133/35000000000000 : ℚ), (-26382185463047363/24455000000000000 : ℚ), (-35622195373463/30000000000000 : ℚ)]
            pairSlope := ![(669002492759/4375000000000 : ℚ), (6192002227054699/3056875000000000 : ℚ), (31650653551/14648437500 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (269/337 : ℚ), (205/256 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (155/176 : ℚ), (331/352 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2377306635103/5000000000000 : ℚ),(4754613270207/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(778821382201/1250000000000 : ℚ),(6230571057609/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(5380672295901/10000000000000 : ℚ),(2690336147951/5000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(3525513141079/5000000000000 : ℚ),(7051026282159/10000000000000 : ℚ)⟩, ⟨(4221868116913/5000000000000 : ℚ),(8443736233827/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-142832095345867/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (312782035695363/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3083597949159/342500000000000 : ℚ), (-6258281434843403/6870000000000000 : ℚ), (-4198351670038467/3670000000000000 : ℚ)]
            pairSlope := ![(11565975416517/85625000000000 : ℚ), (3139863459964231/1717500000000000 : ℚ), (3033940855897/1433593750000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (253/338 : ℚ), (2033/2560 : ℚ)]
            pairUpper := ![(695/2032 : ℚ), (37/44 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4200943980759/10000000000000 : ℚ),(105023599519/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1448064980071/2500000000000 : ℚ),(1158451984057/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1143642602373/2500000000000 : ℚ),(4574570409493/10000000000000 : ℚ)⟩, ⟨(5366893978201/10000000000000 : ℚ),(2683446989101/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8625514283/156250000000 : ℚ),(552032914113/10000000000000 : ℚ)⟩, ⟨(6263577112001/10000000000000 : ℚ),(3131788556001/5000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-57876181295503/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (125399459696819/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(727499993969/85625000000000 : ℚ), (-636883931663857/687000000000000 : ℚ), (-4290920929705091/3670000000000000 : ℚ)]
            pairSlope := ![(10971054590867/85625000000000 : ℚ), (395212077981721/214687500000000 : ℚ), (3068372663547/1433593750000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (253/338 : ℚ), (2033/2560 : ℚ)]
            pairUpper := ![(695/2032 : ℚ), (37/44 : ℚ), (15/16 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4134012949677/10000000000000 : ℚ),(2067006474839/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1424993860191/2500000000000 : ℚ),(1139995088153/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(180351807329/400000000000 : ℚ),(2254397591613/5000000000000 : ℚ)⟩, ⟨(5305396989879/10000000000000 : ℚ),(132634924747/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(261600176113/5000000000000 : ℚ),(523200352227/10000000000000 : ℚ)⟩, ⟨(6209546460177/10000000000000 : ℚ),(3104773230089/5000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-148041890205893/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (319917569946111/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(6955080868229/590000000000000 : ℚ), (-9159260369167/8880000000000 : ℚ), (-317297836164053/305000000000000 : ℚ)]
            pairSlope := ![(207004907053/1152343750000 : ℚ), (137065303535923/69375000000000 : ℚ), (514376980733/257343750000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (127/161 : ℚ), (675/896 : ℚ)]
            pairUpper := ![(51/128 : ℚ), (7/8 : ℚ), (81/88 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1088543310337/2500000000000 : ℚ),(4354173241349/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2962199721723/5000000000000 : ℚ),(5924399443447/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(527035878549/1000000000000 : ℚ),(5270358785491/10000000000000 : ℚ)⟩, ⟨(4654666400153/10000000000000 : ℚ),(2327333200077/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩, ⟨(7994776664653/10000000000000 : ℚ),(3997388332327/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-12005404695177/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (25669066645871/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(6618159910751/590000000000000 : ℚ), (-97316501343501/92500000000000 : ℚ), (-647494706160497/610000000000000 : ℚ)]
            pairSlope := ![(791259246649/4609375000000 : ℚ), (46110814828253/23125000000000 : ℚ), (259682299870763/128671875000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (127/161 : ℚ), (675/896 : ℚ)]
            pairUpper := ![(51/128 : ℚ), (7/8 : ℚ), (81/88 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(428764453399/1000000000000 : ℚ),(4287644533991/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(364617423947/625000000000 : ℚ),(5833878783153/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1041643406607/2000000000000 : ℚ),(1302054258259/2500000000000 : ℚ)⟩, ⟨(4589214411347/10000000000000 : ℚ),(1147303602837/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩, ⟨(3980855906133/5000000000000 : ℚ),(7961711812267/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-129256077542483/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (293718783403881/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(49151491020037/4860000000000000 : ℚ), (-92735828348919441/105010000000000000 : ℚ), (-1118482377689557/1090000000000000 : ℚ)]
            pairSlope := ![(9285115195631/60750000000000 : ℚ), (1471235072494563/820390625000000 : ℚ), (844073799683/425781250000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (239/324 : ℚ), (957/1280 : ℚ)]
            pairUpper := ![(415/1136 : ℚ), (281/337 : ℚ), (235/256 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3801649339483/10000000000000 : ℚ),(950412334871/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5439236729701/10000000000000 : ℚ),(2719618364851/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2198734593281/5000000000000 : ℚ),(4397469186563/10000000000000 : ℚ)⟩, ⟨(1140079988311/2500000000000 : ℚ),(912063990649/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(659490230491/10000000000000 : ℚ),(164872557623/2500000000000 : ℚ)⟩, ⟨(612218334269/1000000000000 : ℚ),(6122183342691/10000000000000 : ℚ)⟩, ⟨(992076893997/1250000000000 : ℚ),(7936615151977/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-52278340836663/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (117539096052939/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(9310197063929/972000000000000 : ℚ), (-589504031547427/656312500000000 : ℚ), (-142617467897803/136250000000000 : ℚ)]
            pairSlope := ![(44177938444159/303750000000000 : ℚ), (23690167765660989/13126250000000000 : ℚ), (1704116140303/851562500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (239/324 : ℚ), (957/1280 : ℚ)]
            pairUpper := ![(415/1136 : ℚ), (281/337 : ℚ), (235/256 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3734167202617/10000000000000 : ℚ),(1867083601309/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(166958943257/312500000000 : ℚ),(213707447369/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(4331072458861/10000000000000 : ℚ),(2165536229431/5000000000000 : ℚ)⟩, ⟨(2247244968291/5000000000000 : ℚ),(4494489936583/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(627107297629/10000000000000 : ℚ),(62710729763/1000000000000 : ℚ)⟩, ⟨(1213361324987/2000000000000 : ℚ),(758350828117/1250000000000 : ℚ)⟩, ⟨(1975680554297/2500000000000 : ℚ),(7902722217189/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-78033361441987/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (213764400429543/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(12173177968681/1195000000000000 : ℚ), (-511278425068491/660312500000000 : ℚ), (-205235365091283/317000000000000 : ℚ)]
          pairSlope := ![(-201601153709/3734375000000 : ℚ), (109976873963779/66031250000000 : ℚ), (37213471058049/24765625000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (49/74 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(79/640 : ℚ), (269/320 : ℚ), (1153/1408 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2295098865939/10000000000000 : ℚ),(114754943297/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1979300003977/5000000000000 : ℚ),(791720001591/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(657103481907/2000000000000 : ℚ),(12834052381/39062500000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(34403867/9765625000 : ℚ),(35229559809/10000000000000 : ℚ)⟩, ⟨(3128932677251/5000000000000 : ℚ),(6257865354503/10000000000000 : ℚ)⟩, ⟨(145764568181/250000000000 : ℚ),(5830582727241/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-31267447039189/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (84747577126399/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(22533609720399/2390000000000000 : ℚ), (-16604010433730741/21130000000000000 : ℚ), (-129781589788053/198125000000000 : ℚ)]
          pairSlope := ![(-189240174997/3734375000000 : ℚ), (110455746472511/66031250000000 : ℚ), (1164643885229/773925781250 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (49/74 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(79/640 : ℚ), (269/320 : ℚ), (1153/1408 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1116694537113/5000000000000 : ℚ),(2233389074227/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1926081298327/5000000000000 : ℚ),(770432519331/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1609244357941/5000000000000 : ℚ),(3218488715883/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(31730694123/10000000000000 : ℚ),(7932673531/2500000000000 : ℚ)⟩, ⟨(1240755832217/2000000000000 : ℚ),(3101889580543/5000000000000 : ℚ)⟩, ⟨(5772624315087/10000000000000 : ℚ),(360789019693/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-20985465744261/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (257579311520763/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(586112039238949/50810000000000000 : ℚ), (-511278425068491/660312500000000 : ℚ), (-1137894290041773/1295000000000000 : ℚ)]
          pairSlope := ![(15688149692943/158781250000000 : ℚ), (109976873963779/66031250000000 : ℚ), (2279995774617/1264648437500 : ℚ)]
          pairLower := ![(-61/624 : ℚ), (49/74 : ℚ), (89/128 : ℚ)]
          pairUpper := ![(99/320 : ℚ), (269/320 : ℚ), (619/704 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1543048951783/5000000000000 : ℚ),(3086097903567/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(298124203149/625000000000 : ℚ),(953997450077/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2345860461/1250000000000 : ℚ),(18766883689/10000000000000 : ℚ)⟩, ⟨(657103481907/2000000000000 : ℚ),(12834052381/39062500000 : ℚ)⟩, ⟨(3748746729617/10000000000000 : ℚ),(1874373364809/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(16841085289/400000000000 : ℚ),(210513566113/5000000000000 : ℚ)⟩, ⟨(3128932677251/5000000000000 : ℚ),(6257865354503/10000000000000 : ℚ)⟩, ⟨(7065104219969/10000000000000 : ℚ),(706510421997/1000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-42274877642099/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (102679683920737/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(109778952101629/10162000000000000 : ℚ), (-16604010433730741/21130000000000000 : ℚ), (-1157497343512603/1295000000000000 : ℚ)]
          pairSlope := ![(7416494257887/79390625000000 : ℚ), (110455746472511/66031250000000 : ℚ), (36724022192583/20234375000000 : ℚ)]
          pairLower := ![(-61/624 : ℚ), (49/74 : ℚ), (89/128 : ℚ)]
          pairUpper := ![(99/320 : ℚ), (269/320 : ℚ), (619/704 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3019634117291/10000000000000 : ℚ),(754908529323/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4667258360033/10000000000000 : ℚ),(2333629180017/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1044189789/625000000000 : ℚ),(133656293/80000000000 : ℚ)⟩, ⟨(1609244357941/5000000000000 : ℚ),(3218488715883/10000000000000 : ℚ)⟩, ⟨(1840624108329/5000000000000 : ℚ),(3681248216659/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39704007549/1000000000000 : ℚ),(397040075491/10000000000000 : ℚ)⟩, ⟨(1240755832217/2000000000000 : ℚ),(3101889580543/5000000000000 : ℚ)⟩, ⟨(7019795688711/10000000000000 : ℚ),(877474461089/1250000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-105338351545399/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (258214143600243/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(6815713061943/1090000000000000 : ℚ), (-8241998915597377/9230000000000000 : ℚ), (-1339200497262261/1726250000000000 : ℚ)]
          pairSlope := ![(310217264253/3406250000000 : ℚ), (52355165808581/28843750000000 : ℚ), (36071450264751/21578125000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (211/296 : ℚ), (419/640 : ℚ)]
          pairUpper := ![(89/320 : ℚ), (139/160 : ℚ), (599/704 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3098186810157/10000000000000 : ℚ),(1549093405079/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1195435850001/2500000000000 : ℚ),(956348680001/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(200467979777/500000000000 : ℚ),(4009359595541/10000000000000 : ℚ)⟩, ⟨(3982923319/12500000000 : ℚ),(3186338655201/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(315826142939/10000000000000 : ℚ),(15791307147/500000000000 : ℚ)⟩, ⟨(3419684279083/5000000000000 : ℚ),(6839368558167/10000000000000 : ℚ)⟩, ⟨(6465561406541/10000000000000 : ℚ),(3232780703271/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-42443550165783/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (20588040327679/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6359593762949/1090000000000000 : ℚ), (-8385726864126907/9230000000000000 : ℚ), (-10873906588611683/13810000000000000 : ℚ)]
          pairSlope := ![(291368360017/3406250000000 : ℚ), (105425969935859/57687500000000 : ℚ), (36233942343247/21578125000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (211/296 : ℚ), (419/640 : ℚ)]
          pairUpper := ![(89/320 : ℚ), (139/160 : ℚ), (599/704 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3031682154697/10000000000000 : ℚ),(1515841077349/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(584887509309/1250000000000 : ℚ),(4679100074473/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(394207194977/1000000000000 : ℚ),(3942071949771/10000000000000 : ℚ)⟩, ⟨(3119562095009/10000000000000 : ℚ),(311956209501/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(296251172517/10000000000000 : ℚ),(148125586259/5000000000000 : ℚ)⟩, ⟨(6791422488577/10000000000000 : ℚ),(3395711244289/5000000000000 : ℚ)⟩, ⟨(3206778426743/5000000000000 : ℚ),(6413556853487/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-131918484892027/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (297513646498719/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-103201522584503/5683750000000000 : ℚ), (-8241998915597377/9230000000000000 : ℚ), (-2773503037410549/2808125000000000 : ℚ)]
          pairSlope := ![(3999330996063/14209375000000 : ℚ), (52355165808581/28843750000000 : ℚ), (848417304009/438769531250 : ℚ)]
          pairLower := ![(167/2496 : ℚ), (211/296 : ℚ), (1897/2560 : ℚ)]
          pairUpper := ![(69/160 : ℚ), (139/160 : ℚ), (317/352 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3879955437999/10000000000000 : ℚ),(1939977719/5000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2754755986099/5000000000000 : ℚ),(5509511972199/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6741772657/10000000000000 : ℚ),(3370886329/5000000000000 : ℚ)⟩, ⟨(200467979777/500000000000 : ℚ),(4009359595541/10000000000000 : ℚ)⟩, ⟨(4451781978551/10000000000000 : ℚ),(556472747319/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1032211258827/10000000000000 : ℚ),(258052814707/2500000000000 : ℚ)⟩, ⟨(3419684279083/5000000000000 : ℚ),(6839368558167/10000000000000 : ℚ)⟩, ⟨(7536935811311/10000000000000 : ℚ),(471058488207/625000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-53375315319743/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (119102668581941/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-794707264085561/45470000000000000 : ℚ), (-8385726864126907/9230000000000000 : ℚ), (-22616991547815651/22465000000000000 : ℚ)]
          pairSlope := ![(19184378508633/71046875000000 : ℚ), (105425969935859/57687500000000 : ℚ), (3423211026389/1755078125000 : ℚ)]
          pairLower := ![(167/2496 : ℚ), (211/296 : ℚ), (1897/2560 : ℚ)]
          pairUpper := ![(69/160 : ℚ), (139/160 : ℚ), (317/352 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3812522522837/10000000000000 : ℚ),(1906261261419/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1082751532563/2000000000000 : ℚ),(169179926963/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(2944541653/5000000000000 : ℚ),(5889083307/10000000000000 : ℚ)⟩, ⟨(394207194977/1000000000000 : ℚ),(3942071949771/10000000000000 : ℚ)⟩, ⟨(877112400399/2000000000000 : ℚ),(1096390500499/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(4948516829/50000000000 : ℚ),(989703365801/10000000000000 : ℚ)⟩, ⟨(6791422488577/10000000000000 : ℚ),(3395711244289/5000000000000 : ℚ)⟩, ⟨(1499514405197/2000000000000 : ℚ),(3748786012993/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 1 cell000Proof cell001Proof

private def cell01Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-81899993205237/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (44074747636281/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(48246826851071/2785000000000000 : ℚ), (-14862500208501011/26750000000000000 : ℚ), (-343642739517679/372500000000000 : ℚ)]
          pairSlope := ![(-4427631715923/174062500000000 : ℚ), (70928362856593/52246093750000 : ℚ), (544417742747/291015625000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (47/82 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(245/1248 : ℚ), (267/352 : ℚ), (589/640 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(602205832391/2500000000000 : ℚ),(481764665913/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4080995151507/10000000000000 : ℚ),(1020248787877/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1112594270991/5000000000000 : ℚ),(2225188541983/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3082542379/250000000000 : ℚ),(123301695161/10000000000000 : ℚ)⟩, ⟨(474149409787/1000000000000 : ℚ),(4741494097871/10000000000000 : ℚ)⟩, ⟨(7991445944651/10000000000000 : ℚ),(1997861486163/2500000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-32846184487463/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (87446151934691/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(89600515427653/5570000000000000 : ℚ), (-14992754261247947/26750000000000000 : ℚ), (-1399751346871911/1490000000000000 : ℚ)]
          pairSlope := ![(-4185032334093/174062500000000 : ℚ), (1133048682157601/835937500000000 : ℚ), (4389716522509/2328125000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (47/82 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(245/1248 : ℚ), (267/352 : ℚ), (589/640 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2346156034817/10000000000000 : ℚ),(1173078017409/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198741254397/500000000000 : ℚ),(3974825087941/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1082059194307/5000000000000 : ℚ),(432823677723/2000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(113662347733/10000000000000 : ℚ),(56831173867/5000000000000 : ℚ)⟩, ⟨(935284290653/2000000000000 : ℚ),(2338210726633/5000000000000 : ℚ)⟩, ⟨(7958333455609/10000000000000 : ℚ),(795833345561/1000000000000 : ℚ)⟩] }
      )
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-117730087529371/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (276943856572107/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(4411717368339/500000000000000 : ℚ), (-24884547420702987/32710000000000000 : ℚ), (-6102066826751183/5867500000000000 : ℚ)]
            pairSlope := ![(4131273433989/31250000000000 : ℚ), (334371413559711/204437500000000 : ℚ), (73491769589717/36671875000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (112/163 : ℚ), (1803/2432 : ℚ)]
            pairUpper := ![(211/624 : ℚ), (141/176 : ℚ), (299/320 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(692529926643/2000000000000 : ℚ),(54103900519/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(128214748413/250000000000 : ℚ),(5128589936521/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1815315574321/5000000000000 : ℚ),(3630631148643/10000000000000 : ℚ)⟩, ⟨(2228726751039/5000000000000 : ℚ),(4457453502079/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(535259318941/10000000000000 : ℚ),(267629659471/5000000000000 : ℚ)⟩, ⟨(686937798739/1250000000000 : ℚ),(5495502389913/10000000000000 : ℚ)⟩, ⟨(8325441375221/10000000000000 : ℚ),(4162720687611/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-9506860250879/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (110634654863183/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2600472756729/312500000000000 : ℚ), (-1577577858901629/2044375000000000 : ℚ), (-12453074764847517/11735000000000000 : ℚ)]
            pairSlope := ![(9791539464291/78125000000000 : ℚ), (3356080602409249/2044375000000000 : ℚ), (74213640875433/36671875000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (112/163 : ℚ), (1803/2432 : ℚ)]
            pairUpper := ![(211/624 : ℚ), (141/176 : ℚ), (299/320 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(679061446491/2000000000000 : ℚ),(424413404057/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2514423974163/5000000000000 : ℚ),(5028847948327/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(3563146264911/10000000000000 : ℚ),(222696641557/625000000000 : ℚ)⟩, ⟨(274453293437/625000000000 : ℚ),(4391252694993/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(253506520719/5000000000000 : ℚ),(507013041439/10000000000000 : ℚ)⟩, ⟨(339682161719/625000000000 : ℚ),(1086982917501/2000000000000 : ℚ)⟩, ⟨(8297233793699/10000000000000 : ℚ),(82972337937/100000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-20227948583839/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (251685285542613/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(10029964646127/1285000000000000 : ℚ), (-2875590496141459/4480000000000000 : ℚ), (-2442240030945083/2390000000000000 : ℚ)]
            pairSlope := ![(3723689493939/32125000000000 : ℚ), (824397275863579/560000000000000 : ℚ), (74056756327123/37343750000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (209/328 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(429/1360 : ℚ), (67/88 : ℚ), (283/304 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2974698321151/10000000000000 : ℚ),(11619915317/39062500000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4660838621159/10000000000000 : ℚ),(116520965529/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2961662691293/10000000000000 : ℚ),(1480831345647/5000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(22184499781/500000000000 : ℚ),(443689995621/10000000000000 : ℚ)⟩, ⟨(2394797283411/5000000000000 : ℚ),(4789594566823/10000000000000 : ℚ)⟩, ⟨(4121304511599/5000000000000 : ℚ),(8242609023199/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-8144227614591/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (4010473779499/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(37694274345099/5140000000000000 : ℚ), (-2907780142784317/4480000000000000 : ℚ), (-2491284427694929/2390000000000000 : ℚ)]
            pairSlope := ![(7036901743917/64250000000000 : ℚ), (824912300327797/560000000000000 : ℚ), (74761809882577/37343750000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (209/328 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(429/1360 : ℚ), (67/88 : ℚ), (283/304 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(581730543899/2000000000000 : ℚ),(363581589937/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1139339141903/2500000000000 : ℚ),(4557356567613/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(361958874907/1250000000000 : ℚ),(2895670999257/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(418818209201/10000000000000 : ℚ),(209409104601/5000000000000 : ℚ)⟩, ⟨(4724744835903/10000000000000 : ℚ),(73824138061/156250000000 : ℚ)⟩, ⟨(2053290280823/2500000000000 : ℚ),(8213161123293/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-62458497640823/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (185804941173489/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(7950376868237/359000000000000 : ℚ), (-6024312683285053/12200000000000000 : ℚ), (-15467406862521483/22310000000000000 : ℚ)]
          pairSlope := ![(-43112948989/7011718750000 : ℚ), (3859946578921527/3050000000000000 : ℚ), (13843564452909/8714843750000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (41/76 : ℚ), (7/12 : ℚ)]
          pairUpper := ![(175/736 : ℚ), (239/324 : ℚ), (2237/2560 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1837014636493/10000000000000 : ℚ),(918507318247/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3440832243953/10000000000000 : ℚ),(1720416121977/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1889381740869/10000000000000 : ℚ),(188938174087/1000000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(206839096829/10000000000000 : ℚ),(20683909683/1000000000000 : ℚ)⟩, ⟨(2198734593281/5000000000000 : ℚ),(4397469186563/10000000000000 : ℚ)⟩, ⟨(6947847072449/10000000000000 : ℚ),(138956941449/200000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-24923734031361/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (73359884012921/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(74090710391063/3590000000000000 : ℚ), (-6064518360974021/12200000000000000 : ℚ), (-1959322519241037/2788750000000000 : ℚ)]
          pairSlope := ![(-327364476461/56093750000000 : ℚ), (3846119529806019/3050000000000000 : ℚ), (13889606079999/8714843750000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (41/76 : ℚ), (7/12 : ℚ)]
          pairUpper := ![(175/736 : ℚ), (239/324 : ℚ), (2237/2560 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(445066679131/2500000000000 : ℚ),(71210668661/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(666908036481/2000000000000 : ℚ),(1667270091203/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(91598472527/500000000000 : ℚ),(1831969450541/10000000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(96252196453/5000000000000 : ℚ),(192504392907/10000000000000 : ℚ)⟩, ⟨(4331072458861/10000000000000 : ℚ),(2165536229431/5000000000000 : ℚ)⟩, ⟨(1725287835839/2500000000000 : ℚ),(6901151343357/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-10256418154619/200000000000000 : ℚ), (-17/10 : ℚ), (-17860159077007/40000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (59573413684377/200000000000000 : ℚ), (27/10 : ℚ), (46542096210159/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(8365152148869/800000000000000 : ℚ), (-13585747273207731/21595000000000000 : ℚ), (-253983800558367/310000000000000 : ℚ)]
          pairSlope := ![(7916441853909/50000000000000 : ℚ), (3950885326054617/2699375000000000 : ℚ), (2618960674851/1501562500000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (185/304 : ℚ), (31/48 : ℚ)]
          pairUpper := ![(137/368 : ℚ), (127/162 : ℚ), (1147/1280 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2626493981911/10000000000000 : ℚ),(328311747739/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(538681669099/1250000000000 : ℚ),(4309453352793/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1307901371773/5000000000000 : ℚ),(2615802743547/10000000000000 : ℚ)⟩, ⟨(1535660582071/5000000000000 : ℚ),(3071321164143/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(173498781713/2500000000000 : ℚ),(693995126853/10000000000000 : ℚ)⟩, ⟨(5182979693549/10000000000000 : ℚ),(103659593871/200000000000 : ℚ)⟩, ⟨(7436255622227/10000000000000 : ℚ),(1859063905557/2500000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-3958108920707/80000000000000 : ℚ), (-7/4 : ℚ), (-35871716366833/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (22747009634041/80000000000000 : ℚ), (11/4 : ℚ), (92489530788523/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(7930699031709/800000000000000 : ℚ), (-2747052187796853/4319000000000000 : ℚ), (-258101204557917/310000000000000 : ℚ)]
          pairSlope := ![(7540074031629/50000000000000 : ℚ), (3953136676413087/2699375000000000 : ℚ), (823250082927/469238281250 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (185/304 : ℚ), (31/48 : ℚ)]
          pairUpper := ![(137/368 : ℚ), (127/162 : ℚ), (1147/1280 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(640566363693/2500000000000 : ℚ),(2562265454773/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(262754348831/625000000000 : ℚ),(4204069581297/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(637910729381/2500000000000 : ℚ),(102065716701/400000000000 : ℚ)⟩, ⟨(751227130303/2500000000000 : ℚ),(3004908521213/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(330270711973/5000000000000 : ℚ),(660541423947/10000000000000 : ℚ)⟩, ⟨(5120282733257/10000000000000 : ℚ),(2560141366629/5000000000000 : ℚ)⟩, ⟨(1848893907539/2500000000000 : ℚ),(7395575630157/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 0 (1/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (1/8 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 1 (1/16 : ℚ)
    (.split 0 (1/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-183454502731747/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (366171180071319/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-766798274623/135000000000000 : ℚ), (-69671680602020189/70030000000000000 : ℚ), (-212195303481319/153750000000000 : ℚ)]
            pairSlope := ![(2154236024983/6750000000000 : ℚ), (8471044221287109/4376875000000000 : ℚ), (4559431974581/1921875000000 : ℚ)]
            pairLower := ![(1/56 : ℚ), (257/337 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(1/2 : ℚ), (155/176 : ℚ), (683/704 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5395720668579/10000000000000 : ℚ),(269786033429/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3390473889549/5000000000000 : ℚ),(6780947779099/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩, ⟨(601351936233/1250000000000 : ℚ),(962163097973/2000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(7095963647751/10000000000000 : ℚ),(886995455969/1250000000000 : ℚ)⟩, ⟨(1842976153737/2000000000000 : ℚ),(4607440384343/5000000000000 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-74681915264989/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (147486080283707/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-247024557119/45000000000000 : ℚ), (-35510606402199239/35015000000000000 : ℚ), (-870423442999579/615000000000000 : ℚ)]
            pairSlope := ![(1734078644753/5625000000000 : ℚ), (8544484183496371/4376875000000000 : ℚ), (23131907308081/9609375000000 : ℚ)]
            pairLower := ![(1/56 : ℚ), (257/337 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(1/2 : ℚ), (155/176 : ℚ), (683/704 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2667211259463/5000000000000 : ℚ),(5334422518927/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(837989092521/1250000000000 : ℚ),(6703912740169/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(949213393281/2000000000000 : ℚ),(2373033483203/5000000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(3525513141079/5000000000000 : ℚ),(7051026282159/10000000000000 : ℚ)⟩, ⟨(1840187677287/2000000000000 : ℚ),(2300234596609/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-207421286008781/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (395602590006027/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-43479226442511/530000000000000 : ℚ), (-69671680602020189/70030000000000000 : ℚ), (-918383227933/585937500000 : ℚ)]
            pairSlope := ![(19246744125259/33125000000000 : ℚ), (8471044221287109/4376875000000000 : ℚ), (1504320727933/585937500000 : ℚ)]
            pairLower := ![(17/112 : ℚ), (257/337 : ℚ), (241/256 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (155/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152515651477/250000000000 : ℚ),(6100626059081/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7325973889/10000000000 : ℚ),(7325973889001/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12312703521/2000000000000 : ℚ),(30781758803/5000000000000 : ℚ)⟩, ⟨(601351936233/1250000000000 : ℚ),(962163097973/2000000000000 : ℚ)⟩, ⟨(4247839636033/5000000000000 : ℚ),(8495679272067/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(7095963647751/10000000000000 : ℚ),(886995455969/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-84630692225461/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (159703156222269/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-42756945232439/530000000000000 : ℚ), (-35510606402199239/35015000000000000 : ℚ), (-6293288151/3906250000 : ℚ)]
            pairSlope := ![(18828472958351/33125000000000 : ℚ), (8544484183496371/4376875000000000 : ℚ), (10199538151/3906250000 : ℚ)]
            pairLower := ![(17/112 : ℚ), (257/337 : ℚ), (241/256 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (155/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3022524722337/5000000000000 : ℚ),(241801977787/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7259234373739/10000000000000 : ℚ),(362961718687/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(56025400713/10000000000000 : ℚ),(28012700357/5000000000000 : ℚ)⟩, ⟨(949213393281/2000000000000 : ℚ),(2373033483203/5000000000000 : ℚ)⟩, ⟨(8470069277349/10000000000000 : ℚ),(169401385547/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(3525513141079/5000000000000 : ℚ),(7051026282159/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-158467249878163/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (333923306948541/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(148018794292901/37890000000000000 : ℚ), (-1067846742891769/1271250000000000 : ℚ), (-62985255058267/46000000000000 : ℚ)]
            pairSlope := ![(73757740339063/296015625000000 : ℚ), (2216772304411379/1271250000000000 : ℚ), (424219142119/179687500000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (119/169 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(1831/4064 : ℚ), (37/44 : ℚ), (31/32 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4660801467003/10000000000000 : ℚ),(1165200366751/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6183764943491/10000000000000 : ℚ),(1545941235873/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(3878668769439/10000000000000 : ℚ),(24241679809/62500000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(290418013353/2500000000000 : ℚ),(1161672053413/10000000000000 : ℚ)⟩, ⟨(6263577112001/10000000000000 : ℚ),(3131788556001/5000000000000 : ℚ)⟩, ⟨(4589249150787/5000000000000 : ℚ),(367139932063/400000000000 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-12867050838227/16000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (134133122672307/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(142161738087209/37890000000000000 : ℚ), (-4340767007991433/5085000000000000 : ℚ), (-322909956503057/230000000000000 : ℚ)]
            pairSlope := ![(8859557524817/37001953125000 : ℚ), (1114615340715019/635625000000000 : ℚ), (2151937770591/898437500000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (119/169 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(1831/4064 : ℚ), (37/44 : ℚ), (31/32 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(919075059873/2000000000000 : ℚ),(2297687649683/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1524240030367/2500000000000 : ℚ),(6096960121469/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3811234807213/10000000000000 : ℚ),(1905617403607/5000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(279068155867/2500000000000 : ℚ),(1116272623469/10000000000000 : ℚ)⟩, ⟨(6209546460177/10000000000000 : ℚ),(3104773230089/5000000000000 : ℚ)⟩, ⟨(286373112233/312500000000 : ℚ),(9163939591457/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-180166256838067/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (362024922575169/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3245506123082087/74370000000000000 : ℚ), (-1067846742891769/1271250000000000 : ℚ), (-946357999097/605468750000 : ℚ)]
            pairSlope := ![(261556717736039/581015625000000 : ℚ), (2216772304411379/1271250000000000 : ℚ), (1551826749097/605468750000 : ℚ)]
            pairLower := ![(13/128 : ℚ), (119/169 : ℚ), (481/512 : ℚ)]
            pairUpper := ![(71/127 : ℚ), (37/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5299007554059/10000000000000 : ℚ),(264950377703/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6704165232873/10000000000000 : ℚ),(3352082616437/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(3878668769439/10000000000000 : ℚ),(24241679809/62500000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(520076827279/2500000000000 : ℚ),(2080307309117/10000000000000 : ℚ)⟩, ⟨(6263577112001/10000000000000 : ℚ),(3131788556001/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-14663750460161/16000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (145767223548353/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3167513768625517/74370000000000000 : ℚ), (-4340767007991433/5085000000000000 : ℚ), (-972699375137/605468750000 : ℚ)]
            pairSlope := ![(63567789396679/145253906250000 : ℚ), (1114615340715019/635625000000000 : ℚ), (1578168125137/605468750000 : ℚ)]
            pairLower := ![(13/128 : ℚ), (119/169 : ℚ), (481/512 : ℚ)]
            pairUpper := ![(71/127 : ℚ), (37/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(523705373577/1000000000000 : ℚ),(5237053735771/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6625782888561/10000000000000 : ℚ),(3312891444281/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(3811234807213/10000000000000 : ℚ),(1905617403607/5000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(40413849703/200000000000 : ℚ),(2020692485151/10000000000000 : ℚ)⟩, ⟨(6209546460177/10000000000000 : ℚ),(3104773230089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (1/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-174001373372379/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (354175061924349/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-88034057842021/3861750000000000 : ℚ), (-61510982429747/63600000000000 : ℚ), (-6766679875609759/5190000000000000 : ℚ)]
            pairSlope := ![(234162640609901/603398437500000 : ℚ), (189034776110887/99375000000000 : ℚ), (92898018450391/40546875000000 : ℚ)]
            pairLower := ![(61/1016 : ℚ), (121/161 : ℚ), (383/448 : ℚ)]
            pairUpper := ![(137/256 : ℚ), (7/8 : ℚ), (169/176 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5117687452127/10000000000000 : ℚ),(159927732879/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6558797443043/10000000000000 : ℚ),(1639699360761/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5032427687/10000000000000 : ℚ),(629053461/1250000000000 : ℚ)⟩, ⟨(2312387637621/5000000000000 : ℚ),(4624775275243/10000000000000 : ℚ)⟩, ⟨(163729170133/250000000000 : ℚ),(6549166805321/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩, ⟨(4481051174743/5000000000000 : ℚ),(8962102349487/10000000000000 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-70764309254881/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (142514606013857/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-570296753424291/25745000000000000 : ℚ), (-522254087685553/530000000000000 : ℚ), (-3466045284025459/2595000000000000 : ℚ)]
            pairSlope := ![(75673387856757/201132812500000 : ℚ), (5082089198781/2650000000000 : ℚ), (188334197143939/81093750000000 : ℚ)]
            pairLower := ![(61/1016 : ℚ), (121/161 : ℚ), (383/448 : ℚ)]
            pairUpper := ![(137/256 : ℚ), (7/8 : ℚ), (169/176 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1263648379551/2500000000000 : ℚ),(1010918703641/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6477936636993/10000000000000 : ℚ),(3238968318497/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4372193249/10000000000000 : ℚ),(17488773/40000000000 : ℚ)⟩, ⟨(2279599817949/5000000000000 : ℚ),(4559199635899/10000000000000 : ℚ)⟩, ⟨(3249017826833/5000000000000 : ℚ),(6498035653667/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩, ⟨(8943934317873/10000000000000 : ℚ),(4471967158937/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-40795661069007/40000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (391455259375491/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5112035721939667/37130000000000000 : ℚ), (-61510982429747/63600000000000 : ℚ), (-4876091368/3173828125 : ℚ)]
            pairSlope := ![(413961575146187/580156250000000 : ℚ), (189034776110887/99375000000000 : ℚ), (8049919493/3173828125 : ℚ)]
            pairLower := ![(437/2032 : ℚ), (121/161 : ℚ), (831/896 : ℚ)]
            pairUpper := ![(43/64 : ℚ), (7/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5999361921911/10000000000000 : ℚ),(749920240239/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1812292867479/2500000000000 : ℚ),(7249171469917/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9857933801/625000000000 : ℚ),(157726940817/10000000000000 : ℚ)⟩, ⟨(2312387637621/5000000000000 : ℚ),(4624775275243/10000000000000 : ℚ)⟩, ⟨(8160018401599/10000000000000 : ℚ),(5100011501/6250000000 : ℚ)⟩]
            upperPowers := ![⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-83200116127167/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (157979919381493/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5058141811518789/37130000000000000 : ℚ), (-522254087685553/530000000000000 : ℚ), (-801642934749/507812500000 : ℚ)]
            pairSlope := ![(16275952881227/23206250000000 : ℚ), (5082089198781/2650000000000 : ℚ), (1309455434749/507812500000 : ℚ)]
            pairLower := ![(437/2032 : ℚ), (121/161 : ℚ), (831/896 : ℚ)]
            pairUpper := ![(43/64 : ℚ), (7/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5942865437653/10000000000000 : ℚ),(2971432718827/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7180905426431/10000000000000 : ℚ),(14025205911/19531250000 : ℚ)⟩]
            lowerPowers := ![⟨(73030415423/5000000000000 : ℚ),(146060830847/10000000000000 : ℚ)⟩, ⟨(2279599817949/5000000000000 : ℚ),(4559199635899/10000000000000 : ℚ)⟩, ⟨(8129349378929/10000000000000 : ℚ),(812934937893/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-150401145358683/200000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (323118227657781/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-73491093996577/10510000000000000 : ℚ), (-31516531670341617/38890000000000000 : ℚ), (-28483409026687/22000000000000 : ℚ)]
            pairSlope := ![(25219470847321/82109375000000 : ℚ), (16587866375936433/9722500000000000 : ℚ), (24506722953/10742187500 : ℚ)]
            pairLower := ![(13/568 : ℚ), (56/81 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(1103/2272 : ℚ), (281/337 : ℚ), (491/512 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4423563098783/10000000000000 : ℚ),(138236346837/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5983670882551/10000000000000 : ℚ),(747958860319/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18615579/500000000000 : ℚ),(372311581/10000000000000 : ℚ)⟩, ⟨(1845729809167/5000000000000 : ℚ),(738291923667/2000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(177648446323/1250000000000 : ℚ),(284237514117/2000000000000 : ℚ)⟩, ⟨(612218334269/1000000000000 : ℚ),(6122183342691/10000000000000 : ℚ)⟩, ⟨(4465407921137/5000000000000 : ℚ),(357232633691/400000000000 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-61001496401087/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (129667341081487/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8867407556533/1313750000000000 : ℚ), (-6401568888827759/7778000000000000 : ℚ), (-364700059213327/275000000000000 : ℚ)]
            pairSlope := ![(97301702426479/328437500000000 : ℚ), (66682412358254523/38890000000000000 : ℚ), (2483844178529/1074218750000 : ℚ)]
            pairLower := ![(13/568 : ℚ), (56/81 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(1103/2272 : ℚ), (281/337 : ℚ), (491/512 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4357249742933/10000000000000 : ℚ),(2178624871467/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2946985024579/5000000000000 : ℚ),(5893970049159/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(308238083/10000000000000 : ℚ),(77059521/2500000000000 : ℚ)⟩, ⟨(905989743219/2500000000000 : ℚ),(3623958972877/10000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(342688687783/2500000000000 : ℚ),(1370754751133/10000000000000 : ℚ)⟩, ⟨(1213361324987/2000000000000 : ℚ),(758350828117/1250000000000 : ℚ)⟩, ⟨(4456067029373/5000000000000 : ℚ),(8912134058747/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-7088742299037/8000000000000 : ℚ)]
            slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (358284186217791/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10745393654637/130000000000000 : ℚ), (-31516531670341617/38890000000000000 : ℚ), (-113750214937/74218750000 : ℚ)]
            pairSlope := ![(2286460458033/4062500000000 : ℚ), (16587866375936433/9722500000000000 : ℚ), (187968964937/74218750000 : ℚ)]
            pairLower := ![(181/1136 : ℚ), (56/81 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(43/71 : ℚ), (281/337 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1303077628499/2500000000000 : ℚ),(5212310513997/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3317446168683/5000000000000 : ℚ),(6634892337367/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17544890663/2500000000000 : ℚ),(70179562653/10000000000000 : ℚ)⟩, ⟨(1845729809167/5000000000000 : ℚ),(738291923667/2000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1291032849823/5000000000000 : ℚ),(2582065699647/10000000000000 : ℚ)⟩, ⟨(612218334269/1000000000000 : ℚ),(6122183342691/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-72097156375157/80000000000000 : ℚ)]
            slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (144216974686103/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-411734385140177/5070000000000000 : ℚ), (-6401568888827759/7778000000000000 : ℚ), (-292188170889/185546875000 : ℚ)]
            pairSlope := ![(87120779967509/158437500000000 : ℚ), (66682412358254523/38890000000000000 : ℚ), (477735045889/185546875000 : ℚ)]
            pairLower := ![(181/1136 : ℚ), (56/81 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(43/71 : ℚ), (281/337 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2574898441969/5000000000000 : ℚ),(5149796883939/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3277658515593/5000000000000 : ℚ),(6555317031187/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(32010737051/5000000000000 : ℚ),(64021474103/10000000000000 : ℚ)⟩, ⟨(905989743219/2500000000000 : ℚ),(3623958972877/10000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(125906397603/500000000000 : ℚ),(2518127952061/10000000000000 : ℚ)⟩, ⟨(1213361324987/2000000000000 : ℚ),(758350828117/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-135339247757877/200000000000000 : ℚ), (-17/10 : ℚ), (-119267397042763/200000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (60469610892183/40000000000000 : ℚ), (27/10 : ℚ), (279215318794959/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(1926171587709/129200000000000 : ℚ), (-14862500208501011/26750000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
        pairSlope := ![(5792827734603/25234375000000 : ℚ), (70928362856593/52246093750000 : ℚ), (3679124711111/1562500000000 : ℚ)]
        pairLower := ![(-1/16 : ℚ), (47/82 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(71/156 : ℚ), (267/352 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(995141527631/2500000000000 : ℚ),(159222644421/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3507864618903/10000000000000 : ℚ),(438483077363/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(1399759511393/2500000000000 : ℚ),(5599038045573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2585327025879/5000000000000 : ℚ),(5170654051759/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1112594270991/5000000000000 : ℚ),(2225188541983/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(596940617251/5000000000000 : ℚ),(1193881234503/10000000000000 : ℚ)⟩, ⟨(474149409787/1000000000000 : ℚ),(4741494097871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-54785350948059/80000000000000 : ℚ), (-7/4 : ℚ), (-48166570670523/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (121095406805109/80000000000000 : ℚ), (11/4 : ℚ), (111568868788707/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(23075541477981/1615000000000000 : ℚ), (-14992754261247947/26750000000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
        pairSlope := ![(44573934518139/201875000000000 : ℚ), (1133048682157601/835937500000000 : ℚ), (3732592816247/1562500000000 : ℚ)]
        pairLower := ![(-1/16 : ℚ), (47/82 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(71/156 : ℚ), (267/352 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3913239353431/10000000000000 : ℚ),(489154919179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3440469333607/10000000000000 : ℚ),(430058666701/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(5504336672959/10000000000000 : ℚ),(17201052103/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1267828054417/2500000000000 : ℚ),(5071312217669/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1082059194307/5000000000000 : ℚ),(432823677723/2000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1147804210401/10000000000000 : ℚ),(573902105201/5000000000000 : ℚ)⟩, ⟨(935284290653/2000000000000 : ℚ),(2338210726633/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 1 (1/16 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-160803568230467/200000000000000 : ℚ), (-17/10 : ℚ), (-147795052274113/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (337014634205187/200000000000000 : ℚ), (27/10 : ℚ), (319581612164457/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1653285015893879/46595000000000000 : ℚ), (-940220990117511/1330000000000000 : ℚ), (-4823124927707/3320312500000 : ℚ)]
          pairSlope := ![(28042206838487/72804687500000 : ℚ), (6518564144587/4156250000000 : ℚ), (8143437427707/3320312500000 : ℚ)]
          pairLower := ![(31/320 : ℚ), (13/20 : ℚ), (683/768 : ℚ)]
          pairUpper := ![(36/71 : ℚ), (141/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2173456651089/5000000000000 : ℚ),(4346913302179/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(312050587227/500000000000 : ℚ),(6241011744541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1183635600609/2000000000000 : ℚ),(2959089001523/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18313511769/10000000000000 : ℚ),(1831351177/1000000000000 : ℚ)⟩, ⟨(781278857061/2500000000000 : ℚ),(625023085649/2000000000000 : ℚ)⟩, ⟨(728552085743/1000000000000 : ℚ),(7285520857431/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1598156150557/10000000000000 : ℚ),(799078075279/5000000000000 : ℚ)⟩, ⟨(686937798739/1250000000000 : ℚ),(5495502389913/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-65301459564863/80000000000000 : ℚ), (-7/4 : ℚ), (-11985017085851/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (135411568582169/80000000000000 : ℚ), (11/4 : ℚ), (128206590858137/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3212367763514189/93190000000000000 : ℚ), (-190502505630237/266000000000000 : ℚ), (-1237733229503/830078125000 : ℚ)]
          pairSlope := ![(54261783995439/145609375000000 : ℚ), (2614030900877/1662500000000 : ℚ), (2067811354503/830078125000 : ℚ)]
          pairLower := ![(31/320 : ℚ), (13/20 : ℚ), (683/768 : ℚ)]
          pairUpper := ![(36/71 : ℚ), (141/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(856072648989/2000000000000 : ℚ),(2140181622473/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(6155071299189/10000000000000 : ℚ),(615507129919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5827572311733/10000000000000 : ℚ),(2913786155867/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1629604509/1000000000000 : ℚ),(16296045091/10000000000000 : ℚ)⟩, ⟨(1529261429717/5000000000000 : ℚ),(611704571887/2000000000000 : ℚ)⟩, ⟨(1448583638799/2000000000000 : ℚ),(1810729548499/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(386199250677/2500000000000 : ℚ),(1544797002709/10000000000000 : ℚ)⟩, ⟨(339682161719/625000000000 : ℚ),(1086982917501/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-160803568230467/200000000000000 : ℚ), (-17/10 : ℚ), (-28711525985167/40000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (337014634205187/200000000000000 : ℚ), (27/10 : ℚ), (62756292730023/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-12174429381090373/229930000000000000 : ℚ), (-58594162843940797/86310000000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
          pairSlope := ![(1650483000011079/3592656250000000 : ℚ), (16509125429820439/10788750000000000 : ℚ), (399224181153/166015625000 : ℚ)]
          pairLower := ![(169/1376 : ℚ), (209/328 : ℚ), (111/128 : ℚ)]
          pairUpper := ![(43/78 : ℚ), (134/169 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4222283233111/10000000000000 : ℚ),(527785404139/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(312050587227/500000000000 : ℚ),(6241011744541/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1452691961343/2500000000000 : ℚ),(5810767845373/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8688890809/2500000000000 : ℚ),(34755563237/10000000000000 : ℚ)⟩, ⟨(2961662691293/10000000000000 : ℚ),(1480831345647/5000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(1336068921121/2500000000000 : ℚ),(1068855136897/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-65301459564863/80000000000000 : ℚ), (-7/4 : ℚ), (-58175629352299/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (135411568582169/80000000000000 : ℚ), (11/4 : ℚ), (25162390213829/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2972365010454617/57482500000000000 : ℚ), (-9886175888928319/14385000000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
          pairSlope := ![(3208219101418617/7185312500000000 : ℚ), (5513067401681723/3596250000000000 : ℚ), (810528835241/332031250000 : ℚ)]
          pairLower := ![(169/1376 : ℚ), (209/328 : ℚ), (111/128 : ℚ)]
          pairUpper := ![(43/78 : ℚ), (134/169 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4155402096591/10000000000000 : ℚ),(259712631037/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(6155071299189/10000000000000 : ℚ),(615507129919/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5718725048597/10000000000000 : ℚ),(2859362524299/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(625918431/200000000000 : ℚ),(31295921551/10000000000000 : ℚ)⟩, ⟨(361958874907/1250000000000 : ℚ),(2895670999257/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(5282624701817/10000000000000 : ℚ),(2641312350909/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 0 cell100Proof cell101Proof

private def cell11Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-149354731753761/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (321700934053287/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-46061195194713/1945000000000000 : ℚ), (-619556794423187/764375000000000 : ℚ), (-7024868695901/6000000000000 : ℚ)]
          pairSlope := ![(1342471824759/3039062500000 : ℚ), (131492492499347/76437500000000 : ℚ), (1511033692267/703125000000 : ℚ)]
          pairLower := ![(17/312 : ℚ), (49/74 : ℚ), (51/64 : ℚ)]
          pairUpper := ![(187/320 : ℚ), (139/160 : ℚ), (669/704 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87855724561/200000000000 : ℚ),(4392786228051/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(595742470469/1000000000000 : ℚ),(5957424704691/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(774505809/2000000000000 : ℚ),(1936264523/5000000000000 : ℚ)⟩, ⟨(657103481907/2000000000000 : ℚ),(12834052381/39062500000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2344592633753/10000000000000 : ℚ),(1172296316877/5000000000000 : ℚ)⟩, ⟨(3419684279083/5000000000000 : ℚ),(6839368558167/10000000000000 : ℚ)⟩, ⟨(4356867401159/5000000000000 : ℚ),(8713734802319/10000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-60569247786807/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (25816378152367/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17972355401387/778000000000000 : ℚ), (-10069688689439491/12230000000000000 : ℚ), (-9577315157097/8000000000000 : ℚ)]
          pairSlope := ![(2614268097441/6078125000000 : ℚ), (26439709917943/15287500000000 : ℚ), (1359013958819/625000000000 : ℚ)]
          pairLower := ![(17/312 : ℚ), (49/74 : ℚ), (51/64 : ℚ)]
          pairUpper := ![(187/320 : ℚ), (139/160 : ℚ), (669/704 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4326374841913/10000000000000 : ℚ),(2163187420957/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(366709916937/625000000000 : ℚ),(5867358670993/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(837046161/2500000000000 : ℚ),(669636929/2000000000000 : ℚ)⟩, ⟨(1609244357941/5000000000000 : ℚ),(3218488715883/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(228245370549/1000000000000 : ℚ),(2282453705491/10000000000000 : ℚ)⟩, ⟨(6791422488577/10000000000000 : ℚ),(3395711244289/5000000000000 : ℚ)⟩, ⟨(8691545563853/10000000000000 : ℚ),(4345772781927/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-185580748613943/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (73767517129161/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-27872732025819/184000000000000 : ℚ), (-619556794423187/764375000000000 : ℚ), (-46734014361/31738281250 : ℚ)]
          pairSlope := ![(9215293978397/11500000000000 : ℚ), (131492492499347/76437500000000 : ℚ), (78472295611/31738281250 : ℚ)]
          pairLower := ![(43/208 : ℚ), (49/74 : ℚ), (115/128 : ℚ)]
          pairUpper := ![(59/80 : ℚ), (139/160 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5458257312173/10000000000000 : ℚ),(2729128656087/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6830325660107/10000000000000 : ℚ),(1707581415027/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(141773096719/10000000000000 : ℚ),(1772163709/125000000000 : ℚ)⟩, ⟨(657103481907/2000000000000 : ℚ),(12834052381/39062500000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩, ⟨(3419684279083/5000000000000 : ℚ),(6839368558167/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-75563605264753/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (148591758122577/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-138357747782183/920000000000000 : ℚ), (-10069688689439491/12230000000000000 : ℚ), (-307096713647/203125000000 : ℚ)]
          pairSlope := ![(9094698596373/11500000000000 : ℚ), (26439709917943/15287500000000 : ℚ), (510221713647/203125000000 : ℚ)]
          pairLower := ![(43/208 : ℚ), (49/74 : ℚ), (115/128 : ℚ)]
          pairUpper := ![(59/80 : ℚ), (139/160 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1349350094013/2500000000000 : ℚ),(5397400376053/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6754170823753/10000000000000 : ℚ),(3377085411877/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26205598169/2000000000000 : ℚ),(65513995423/5000000000000 : ℚ)⟩, ⟨(1609244357941/5000000000000 : ℚ),(3218488715883/10000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩, ⟨(6791422488577/10000000000000 : ℚ),(3395711244289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-135339247757877/200000000000000 : ℚ), (-17/10 : ℚ), (-110557459487579/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (60469610892183/40000000000000 : ℚ), (27/10 : ℚ), (266197035215313/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(938323832647/500000000000000 : ℚ), (-6024312683285053/12200000000000000 : ℚ), (-3892193008657/3125000000000 : ℚ)]
          pairSlope := ![(21572623658081/62500000000000 : ℚ), (3859946578921527/3050000000000000 : ℚ), (7017193008657/3125000000000 : ℚ)]
          pairLower := ![(-1/184 : ℚ), (41/76 : ℚ), (19/24 : ℚ)]
          pairUpper := ![(99/184 : ℚ), (239/324 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(995141527631/2500000000000 : ℚ),(159222644421/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3251689984927/10000000000000 : ℚ),(101615312029/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(1399759511393/2500000000000 : ℚ),(5599038045573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4929574726209/10000000000000 : ℚ),(492957472621/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7673471/10000000000000 : ℚ),(59949/78125000000 : ℚ)⟩, ⟨(1889381740869/10000000000000 : ℚ),(188938174087/1000000000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(375177598313/2000000000000 : ℚ),(937943995783/5000000000000 : ℚ)⟩, ⟨(2198734593281/5000000000000 : ℚ),(4397469186563/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-54785350948059/80000000000000 : ℚ), (-7/4 : ℚ), (-8917274766559/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (121095406805109/80000000000000 : ℚ), (11/4 : ℚ), (106217755276281/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(113701852243/62500000000000 : ℚ), (-6064518360974021/12200000000000000 : ℚ), (-3984895650151/3125000000000 : ℚ)]
          pairSlope := ![(5228585438203/15625000000000 : ℚ), (3846119529806019/3050000000000000 : ℚ), (7109895650151/3125000000000 : ℚ)]
          pairLower := ![(-1/184 : ℚ), (41/76 : ℚ), (19/24 : ℚ)]
          pairUpper := ![(99/184 : ℚ), (239/324 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3913239353431/10000000000000 : ℚ),(489154919179/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(636948197611/2000000000000 : ℚ),(398092623507/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(5504336672959/10000000000000 : ℚ),(17201052103/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(965615957057/2000000000000 : ℚ),(2414039892643/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236489/400000000000 : ℚ),(2956113/5000000000000 : ℚ)⟩, ⟨(91598472527/500000000000 : ℚ),(1831969450541/10000000000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1818644325513/10000000000000 : ℚ),(909322162757/5000000000000 : ℚ)⟩, ⟨(4331072458861/10000000000000 : ℚ),(2165536229431/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-124107001357989/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (286296345695889/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-70532433000331/1290000000000000 : ℚ), (-13585747273207731/21595000000000000 : ℚ), (-2925821155441347/2402500000000000 : ℚ)]
            pairSlope := ![(3336134853281/8062500000000 : ℚ), (3950885326054617/2699375000000000 : ℚ), (4125270192969/1876953125000 : ℚ)]
            pairLower := ![(107/736 : ℚ), (185/304 : ℚ), (79/96 : ℚ)]
            pairUpper := ![(365/736 : ℚ), (127/162 : ℚ), (2427/2560 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(912551480573/2500000000000 : ℚ),(3650205922293/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5301784179553/10000000000000 : ℚ),(2650892089777/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10959635153/2000000000000 : ℚ),(27399087883/5000000000000 : ℚ)⟩, ⟨(1307901371773/5000000000000 : ℚ),(2615802743547/10000000000000 : ℚ)⟩, ⟨(5908276577811/10000000000000 : ℚ),(1477069144453/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(301058318047/2000000000000 : ℚ),(376322897559/2500000000000 : ℚ)⟩, ⟨(5182979693549/10000000000000 : ℚ),(103659593871/200000000000 : ℚ)⟩, ⟨(8658456706457/10000000000000 : ℚ),(4329228353229/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-10031598983187/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (22896520403273/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3194259776767/60000000000000 : ℚ), (-2747052187796853/4319000000000000 : ℚ), (-11974682760261547/9610000000000000 : ℚ)]
            pairSlope := ![(150158933141/375000000000 : ℚ), (3953136676413087/2699375000000000 : ℚ), (2088307891161/938476562500 : ℚ)]
            pairLower := ![(107/736 : ℚ), (185/304 : ℚ), (79/96 : ℚ)]
            pairUpper := ![(365/736 : ℚ), (127/162 : ℚ), (2427/2560 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(716542784513/2000000000000 : ℚ),(1791356961283/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5203754637107/10000000000000 : ℚ),(1300938659277/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6220157939/1250000000000 : ℚ),(49761263513/10000000000000 : ℚ)⟩, ⟨(637910729381/2500000000000 : ℚ),(102065716701/400000000000 : ℚ)⟩, ⟨(1462744988533/2500000000000 : ℚ),(5850979954133/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1453420855917/10000000000000 : ℚ),(726710427959/5000000000000 : ℚ)⟩, ⟨(5120282733257/10000000000000 : ℚ),(2560141366629/5000000000000 : ℚ)⟩, ⟨(53971190473/62500000000 : ℚ),(8635390475681/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-151441387664337/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (64904709465369/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19830533130311/136250000000000 : ℚ), (-13585747273207731/21595000000000000 : ℚ), (-398709377221/265625000000 : ℚ)]
            pairSlope := ![(11548246717533/17031250000000 : ℚ), (3950885326054617/2699375000000000 : ℚ), (664334377221/265625000000 : ℚ)]
            pairLower := ![(367/1472 : ℚ), (185/304 : ℚ), (175/192 : ℚ)]
            pairUpper := ![(57/92 : ℚ), (127/162 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2227079230357/5000000000000 : ℚ),(890831692143/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6009695320867/10000000000000 : ℚ),(1502423830217/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(367339231/15625000000 : ℚ),(235097107841/10000000000000 : ℚ)⟩, ⟨(1307901371773/5000000000000 : ℚ),(2615802743547/10000000000000 : ℚ)⟩, ⟨(7785552075929/10000000000000 : ℚ),(778555207593/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(549117104939/2000000000000 : ℚ),(343198190587/1250000000000 : ℚ)⟩, ⟨(5182979693549/10000000000000 : ℚ),(103659593871/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-61431251003091/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (130247919832591/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-156754744618987/1090000000000000 : ℚ), (-2747052187796853/4319000000000000 : ℚ), (-4095112297507/2656250000000 : ℚ)]
            pairSlope := ![(11322079510811/17031250000000 : ℚ), (3953136676413087/2699375000000000 : ℚ), (6751362297507/2656250000000 : ℚ)]
            pairLower := ![(367/1472 : ℚ), (185/304 : ℚ), (175/192 : ℚ)]
            pairUpper := ![(57/92 : ℚ), (127/162 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4387946500219/10000000000000 : ℚ),(219397325011/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592035999239/1000000000000 : ℚ),(5920359992391/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(219323515847/10000000000000 : ℚ),(27415439481/1250000000000 : ℚ)⟩, ⟨(637910729381/2500000000000 : ℚ),(102065716701/400000000000 : ℚ)⟩, ⟨(774954590083/1000000000000 : ℚ),(7749545900831/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(335080643579/1250000000000 : ℚ),(2680645148633/10000000000000 : ℚ)⟩, ⟨(5120282733257/10000000000000 : ℚ),(2560141366629/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell11Data) reserveBounds (by decide +kernel)

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1/4,0] : Fin 4 → ℝ) i) ((![1/4,1/4,1/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![0,0,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/4,1/4,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/4,1/4,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart016
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,1/2] : Fin 4 → ℝ) i) ((![1/4,1/2,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p))
      ∧ (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1/4,0] : Fin 4 → ℝ) i) ((![1/4,1/4,1/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p)) := by
  exact ⟨HlawkaHalfFarEta12CoverPart002.checkedPacket, HlawkaHalfFarEta12CoverPart016.checkedPacket⟩

#print axioms solution
