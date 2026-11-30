-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_010
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:06:05.77837+00:00
-- url     : https://prove2.me/submissions/32f0e4bb-7365-455c-82cf-472d1674d1db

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
namespace HlawkaHalfFarEta12CoverPart037
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (3/4 : ℚ)) 0 (5/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (5/16 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-6676819022229/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (125246415853359/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2240998675229/70625000000000 : ℚ), (-666656430487303/3310000000000000 : ℚ), (-49473691974211/130000000000000 : ℚ)]
          pairSlope := ![(249840279643/882812500000 : ℚ), (15376930655211/20687500000000 : ℚ), (1132571606471/1015625000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (7/20 : ℚ), (7/16 : ℚ)]
          pairUpper := ![(499/1280 : ℚ), (167/288 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(490942575163/5000000000000 : ℚ),(981885150327/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1159689035679/5000000000000 : ℚ),(2319378071359/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4912296501/62500000000 : ℚ),(785967440161/10000000000000 : ℚ)⟩, ⟨(2296015180501/10000000000000 : ℚ),(1148007590251/5000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-13168102090371/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (48879717233743/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-103578097078681/3390000000000000 : ℚ), (-660635219459463/3310000000000000 : ℚ), (-49614754489189/130000000000000 : ℚ)]
          pairSlope := ![(143391756347/529687500000 : ℚ), (58952509983/80810546875 : ℚ), (1125003670253/1015625000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (7/20 : ℚ), (7/16 : ℚ)]
          pairUpper := ![(499/1280 : ℚ), (167/288 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(940578720739/10000000000000 : ℚ),(47028936037/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1110902664403/5000000000000 : ℚ),(2221805328807/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(149961259591/2000000000000 : ℚ),(187451574489/2500000000000 : ℚ)⟩, ⟨(1117148633573/5000000000000 : ℚ),(2234297267147/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-9423144780671/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (31117480668351/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1172272887315587/16605000000000000 : ℚ), (-666656430487303/3310000000000000 : ℚ), (-12706805224189/20000000000000 : ℚ)]
          pairSlope := ![(22071914939369/51890625000000 : ℚ), (15376930655211/20687500000000 : ℚ), (466535372589/312500000000 : ℚ)]
          pairLower := ![(59/304 : ℚ), (7/20 : ℚ), (37/64 : ℚ)]
          pairUpper := ![(299/640 : ℚ), (167/288 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1385756585391/10000000000000 : ℚ),(86609786587/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180078013127/625000000000 : ℚ),(2881248210033/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(23909569213/2000000000000 : ℚ),(59773923033/5000000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(2277501780801/10000000000000 : ℚ),(1138750890401/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(320306894929/2500000000000 : ℚ),(1281227579717/10000000000000 : ℚ)⟩, ⟨(2296015180501/10000000000000 : ℚ),(1148007590251/5000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-18703388747663/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (12221898236603/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-253900464830641/3690000000000000 : ℚ), (-660635219459463/3310000000000000 : ℚ), (-51414902084171/80000000000000 : ℚ)]
          pairSlope := ![(1185655202809/2882812500000 : ℚ), (58952509983/80810546875 : ℚ), (1868716113511/1250000000000 : ℚ)]
          pairLower := ![(59/304 : ℚ), (7/20 : ℚ), (37/64 : ℚ)]
          pairUpper := ![(299/640 : ℚ), (167/288 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1335956339117/10000000000000 : ℚ),(667978169559/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1388852072341/5000000000000 : ℚ),(2777704144683/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11013888539/1000000000000 : ℚ),(110138885391/10000000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(1107974632233/5000000000000 : ℚ),(2215949264467/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(308347795697/2500000000000 : ℚ),(1233391182789/10000000000000 : ℚ)⟩, ⟨(1117148633573/5000000000000 : ℚ),(2234297267147/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-10455423448063/200000000000000 : ℚ), (-17/10 : ℚ), (-18180883691989/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (60298612326081/200000000000000 : ℚ), (27/10 : ℚ), (85426093275903/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-101459763081/4375000000000 : ℚ), (-795961325429/6953125000000 : ℚ), (-81669125416283/411250000000000 : ℚ)]
            pairSlope := ![(1467564389/6835937500 : ℚ), (899167641123/1738281250000 : ℚ), (124325187997/160644531250 : ℚ)]
            pairLower := ![(1/8 : ℚ), (37/128 : ℚ), (5/16 : ℚ)]
            pairUpper := ![(81/256 : ℚ), (237/512 : ℚ), (649/1024 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(307512454353/10000000000000 : ℚ),(153756227177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(133682968323/2500000000000 : ℚ),(534731873293/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1116640969001/10000000000000 : ℚ),(558320484501/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(790982345147/5000000000000 : ℚ),(316392938059/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(24993186807/200000000000 : ℚ),(1249659340351/10000000000000 : ℚ)⟩, ⟨(2919112270123/10000000000000 : ℚ),(729778067531/2500000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-4036344284697/80000000000000 : ℚ), (-7/4 : ℚ), (-7091058552309/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (23032108420739/80000000000000 : ℚ), (11/4 : ℚ), (32966013402509/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10854594716403/490000000000000 : ℚ), (-49946764025031/445000000000000 : ℚ), (-64815707758923/329000000000000 : ℚ)]
            pairSlope := ![(389503844101/1914062500000 : ℚ), (873043106951/1738281250000 : ℚ), (1222568622837/1606445312500 : ℚ)]
            pairLower := ![(1/8 : ℚ), (37/128 : ℚ), (5/16 : ℚ)]
            pairUpper := ![(81/256 : ℚ), (237/512 : ℚ), (649/1024 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1126212133/39062500000 : ℚ),(288310306049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(253252091153/5000000000000 : ℚ),(506504182307/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(261728504781/2500000000000 : ℚ),(8375312153/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1498455154659/10000000000000 : ℚ),(74922757733/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(300611483981/2500000000000 : ℚ),(48097837437/400000000000 : ℚ)⟩, ⟨(2853303935723/10000000000000 : ℚ),(713325983931/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-31219618995393/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (24014055939399/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3729828253021/57500000000000 : ℚ), (-154319088447653/830000000000000 : ℚ), (-1490440322418911/5225000000000000 : ℚ)]
            pairSlope := ![(668485660211/1796875000000 : ℚ), (558886089027/810546875000 : ℚ), (9562874296493/10205078125000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (187/512 : ℚ), (173/448 : ℚ)]
            pairUpper := ![(51/128 : ℚ), (135/256 : ℚ), (347/512 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(459112044049/5000000000000 : ℚ),(918224088099/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(555880924523/2500000000000 : ℚ),(2223523698093/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(329544029207/5000000000000 : ℚ),(131817611683/2000000000000 : ℚ)⟩, ⟨(766079499497/10000000000000 : ℚ),(383039749749/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(444215059117/2500000000000 : ℚ),(1776860236469/10000000000000 : ℚ)⟩, ⟨(699665859699/2000000000000 : ℚ),(54661395289/156250000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-2459812810103/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (46801501800537/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-125965210837/2000000000000 : ℚ), (-1525962179011/8300000000000 : ℚ), (-148703747265189/522500000000000 : ℚ)]
            pairSlope := ![(5592031817/15625000000 : ℚ), (136773926989/202636718750 : ℚ), (378064075011/408203125000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (187/512 : ℚ), (173/448 : ℚ)]
            pairUpper := ![(51/128 : ℚ), (135/256 : ℚ), (347/512 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(175700915007/2000000000000 : ℚ),(219626143759/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2127340990933/10000000000000 : ℚ),(1063670495467/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(626717793667/10000000000000 : ℚ),(156679448417/2500000000000 : ℚ)⟩, ⟨(146097317119/2000000000000 : ℚ),(182621646399/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(1720909209579/10000000000000 : ℚ),(86045460479/500000000000 : ℚ)⟩, ⟨(686188852849/2000000000000 : ℚ),(1715472132123/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-47504176756941/200000000000000 : ℚ), (-17/10 : ℚ), (-31347357843591/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (31278768253749/40000000000000 : ℚ), (27/10 : ℚ), (24075874301427/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-693874327297099/10970000000000000 : ℚ), (-795961325429/6953125000000 : ℚ), (-77266961096543/173750000000000 : ℚ)]
            pairSlope := ![(6446982126213/17140625000000 : ℚ), (899167641123/1738281250000 : ℚ), (3284170070683/2714843750000 : ℚ)]
            pairLower := ![(269/1312 : ℚ), (37/128 : ℚ), (31/64 : ℚ)]
            pairUpper := ![(53/128 : ℚ), (237/512 : ℚ), (387/512 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(34929541733/250000000000 : ℚ),(1397181669321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184396222609/2000000000000 : ℚ),(460990556523/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2896182245717/10000000000000 : ℚ),(1448091122859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1114623810251/5000000000000 : ℚ),(2229247620503/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4332712011/312500000000 : ℚ),(138646784353/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(24993186807/200000000000 : ℚ),(1249659340351/10000000000000 : ℚ)⟩, ⟨(2348338592021/5000000000000 : ℚ),(4696677184043/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-18860459289459/80000000000000 : ℚ), (-7/4 : ℚ), (-12350321007721/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (61435573579039/80000000000000 : ℚ), (11/4 : ℚ), (46925529109019/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-336951656076591/5485000000000000 : ℚ), (-49946764025031/445000000000000 : ℚ), (-155351573834473/347500000000000 : ℚ)]
            pairSlope := ![(31032478955543/85703125000000 : ℚ), (873043106951/1738281250000 : ℚ), (81729430991/67871093750 : ℚ)]
            pairLower := ![(269/1312 : ℚ), (37/128 : ℚ), (31/64 : ℚ)]
            pairUpper := ![(53/128 : ℚ), (237/512 : ℚ), (387/512 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1347175663531/10000000000000 : ℚ),(336793915883/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110270723283/1250000000000 : ℚ),(176433157253/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(1396263035887/5000000000000 : ℚ),(111701042871/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(266622324483/1250000000000 : ℚ),(426595719173/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(128085722877/10000000000000 : ℚ),(64042861439/5000000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(300611483981/2500000000000 : ℚ),(48097837437/400000000000 : ℚ)⟩, ⟨(4631405010091/10000000000000 : ℚ),(1157851252523/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-64735931103107/200000000000000 : ℚ), (-17/10 : ℚ), (-46855296048053/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (190042368139449/200000000000000 : ℚ), (27/10 : ℚ), (155045369259549/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-625375994717873/5095000000000000 : ℚ), (-154319088447653/830000000000000 : ℚ), (-2372465340477381/4400000000000000 : ℚ)]
            pairSlope := ![(43388657063703/79609375000000 : ℚ), (558886089027/810546875000 : ℚ), (23196309374581/17187500000000 : ℚ)]
            pairLower := ![(1523/5248 : ℚ), (187/512 : ℚ), (967/1792 : ℚ)]
            pairUpper := ![(31/64 : ℚ), (135/256 : ℚ), (201/256 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(1903997973619/10000000000000 : ℚ),(95199898681/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(344524235647/2500000000000 : ℚ),(1378096942589/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(3519303113693/10000000000000 : ℚ),(1759651556847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2871210541843/10000000000000 : ℚ),(717802635461/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22140449061/625000000000 : ℚ),(354247184977/10000000000000 : ℚ)⟩, ⟨(329544029207/5000000000000 : ℚ),(131817611683/2000000000000 : ℚ)⟩, ⟨(1890770708401/10000000000000 : ℚ),(945385354201/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(444215059117/2500000000000 : ℚ),(1776860236469/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-25849670280501/80000000000000 : ℚ), (-7/4 : ℚ), (-3719619681503/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (75082693666651/80000000000000 : ℚ), (11/4 : ℚ), (60890348143119/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-307047952430361/2547500000000000 : ℚ), (-1525962179011/8300000000000 : ℚ), (-2392770711071121/4400000000000000 : ℚ)]
            pairSlope := ![(1318700558373/2487792968750 : ℚ), (136773926989/202636718750 : ℚ), (23160378235561/17187500000000 : ℚ)]
            pairLower := ![(1523/5248 : ℚ), (187/512 : ℚ), (967/1792 : ℚ)]
            pairUpper := ![(31/64 : ℚ), (135/256 : ℚ), (201/256 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(923202510017/5000000000000 : ℚ),(369281004007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(265687120107/2000000000000 : ℚ),(166054450067/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(85321242803/250000000000 : ℚ),(3412849712121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1383871548707/5000000000000 : ℚ),(553548619483/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(66599613271/2000000000000 : ℚ),(83249516589/2500000000000 : ℚ)⟩, ⟨(626717793667/10000000000000 : ℚ),(156679448417/2500000000000 : ℚ)⟩, ⟨(458335290283/2500000000000 : ℚ),(1833341161133/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(1720909209579/10000000000000 : ℚ),(86045460479/500000000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (3/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (3/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-60349835096083/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (181830215098323/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-67021636918697/513750000000000 : ℚ), (-2641001077391837/7452500000000000 : ℚ), (-272782839214643/491250000000000 : ℚ)]
          pairSlope := ![(446234495647/802734375000 : ℚ), (47553196467987/46578125000000 : ℚ), (20970632434969/15351562500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (137/280 : ℚ), (125/224 : ℚ)]
          pairUpper := ![(1211/2560 : ℚ), (367/576 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1774995149883/10000000000000 : ℚ),(443748787471/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(841806551381/2500000000000 : ℚ),(134689048221/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1451506037803/10000000000000 : ℚ),(362876509451/2500000000000 : ℚ)⟩, ⟨(2070081220991/10000000000000 : ℚ),(16172509539/78125000000 : ℚ)⟩]
          upperPowers := ![⟨(1325077501477/10000000000000 : ℚ),(662538750739/5000000000000 : ℚ)⟩, ⟨(2961131322501/10000000000000 : ℚ),(1480565661251/5000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-24066971865717/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (14348986039289/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3512196118239/27400000000000 : ℚ), (-96069841618411/271000000000000 : ℚ), (-220175568857459/393000000000000 : ℚ)]
          pairSlope := ![(289410803061/535156250000 : ℚ), (8559965514303/8468750000000 : ℚ), (20943384284249/15351562500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (137/280 : ℚ), (125/224 : ℚ)]
          pairUpper := ![(1211/2560 : ℚ), (367/576 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(859534709489/5000000000000 : ℚ),(1719069418979/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3261133190747/10000000000000 : ℚ),(815283297687/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1400544697093/10000000000000 : ℚ),(700272348547/5000000000000 : ℚ)⟩, ⟨(2010575959369/10000000000000 : ℚ),(201057595937/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39887471851/312500000000 : ℚ),(1276399099233/10000000000000 : ℚ)⟩, ⟨(180946365649/625000000000 : ℚ),(579028370077/2000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-76089859313753/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (210396597052851/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17679044731847/91500000000000 : ℚ), (-2641001077391837/7452500000000000 : ℚ), (-327291380182963/410000000000000 : ℚ)]
          pairSlope := ![(202598701811/285937500000 : ℚ), (47553196467987/46578125000000 : ℚ), (2720079200041/1601562500000 : ℚ)]
          pairLower := ![(223/608 : ℚ), (137/280 : ℚ), (599/896 : ℚ)]
          pairUpper := ![(691/1280 : ℚ), (367/576 : ℚ), (109/128 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1118968519319/5000000000000 : ℚ),(2237937038639/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(974058319689/2500000000000 : ℚ),(3896233278757/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(666627869619/10000000000000 : ℚ),(33331393481/500000000000 : ℚ)⟩, ⟨(1451506037803/10000000000000 : ℚ),(362876509451/2500000000000 : ℚ)⟩, ⟨(337148160407/1000000000000 : ℚ),(3371481604071/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(946441585027/5000000000000 : ℚ),(378576634011/2000000000000 : ℚ)⟩, ⟨(2961131322501/10000000000000 : ℚ),(1480565661251/5000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-30474461867497/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (83373450939889/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1609590593383333/8418000000000000 : ℚ), (-96069841618411/271000000000000 : ℚ), (-166172577212661/205000000000000 : ℚ)]
          pairSlope := ![(1426670309969/2055175781250 : ℚ), (8559965514303/8468750000000 : ℚ), (273350935557/160156250000 : ℚ)]
          pairLower := ![(223/608 : ℚ), (137/280 : ℚ), (599/896 : ℚ)]
          pairUpper := ![(691/1280 : ℚ), (367/576 : ℚ), (109/128 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(272093409531/1250000000000 : ℚ),(2176747276249/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3789702315449/10000000000000 : ℚ),(75794046309/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(317010417947/5000000000000 : ℚ),(126804167179/2000000000000 : ℚ)⟩, ⟨(1400544697093/10000000000000 : ℚ),(700272348547/5000000000000 : ℚ)⟩, ⟨(3304279188137/10000000000000 : ℚ),(1652139594069/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(183542741271/1000000000000 : ℚ),(1835427412711/10000000000000 : ℚ)⟩, ⟨(180946365649/625000000000 : ℚ),(579028370077/2000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (9/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-17220404783643/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (227426659369911/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-55209319627151/240000000000000 : ℚ), (-712727847551151/1445000000000000 : ℚ), (-48945885391979/72500000000000 : ℚ)]
            pairSlope := ![(1173743635759/1500000000000 : ℚ), (901870381833957/722500000000000 : ℚ), (6948662655319/4531250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (77/134 : ℚ), (277/448 : ℚ)]
            pairUpper := ![(89/160 : ℚ), (25/36 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2532412468181/10000000000000 : ℚ),(1266206234091/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2105802401573/5000000000000 : ℚ),(4211604803147/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2240484802487/10000000000000 : ℚ),(280060600311/1250000000000 : ℚ)⟩, ⟨(682629020379/2500000000000 : ℚ),(2730516081517/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1026122165737/5000000000000 : ℚ),(82089773259/400000000000 : ℚ)⟩, ⟨(1868061955003/5000000000000 : ℚ),(3736123910007/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-34563428878199/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (90328465951031/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-27398694334393/120000000000000 : ℚ), (-1434432785262979/2890000000000000 : ℚ), (-594626427857621/870000000000000 : ℚ)]
            pairSlope := ![(576560483561/750000000000 : ℚ), (898079394320361/722500000000000 : ℚ), (20887264265147/13593750000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (77/134 : ℚ), (277/448 : ℚ)]
            pairUpper := ![(89/160 : ℚ), (25/36 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2468816348441/10000000000000 : ℚ),(1234408174221/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(410583936141/1000000000000 : ℚ),(4105839361411/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1089635648213/5000000000000 : ℚ),(2179271296427/10000000000000 : ℚ)⟩, ⟨(2665660437507/10000000000000 : ℚ),(666415109377/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1992932391877/10000000000000 : ℚ),(996466195939/5000000000000 : ℚ)⟩, ⟨(3668623525813/10000000000000 : ℚ),(1834311762907/5000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-103337804471179/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (255115543601943/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2809994649269437/9122500000000000 : ℚ), (-712727847551151/1445000000000000 : ℚ), (-2610622536641607/2890000000000000 : ℚ)]
            pairSlope := ![(6681483894933/7126953125000 : ℚ), (901870381833957/722500000000000 : ℚ), (4130204623853/2257812500000 : ℚ)]
            pairLower := ![(2171/4736 : ℚ), (77/134 : ℚ), (1279/1792 : ℚ)]
            pairUpper := ![(49/80 : ℚ), (25/36 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3039347190327/10000000000000 : ℚ),(379918398791/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2362180959277/5000000000000 : ℚ),(944872383711/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1217222440387/10000000000000 : ℚ),(304305610097/2500000000000 : ℚ)⟩, ⟨(2240484802487/10000000000000 : ℚ),(280060600311/1250000000000 : ℚ)⟩, ⟨(4022887203681/10000000000000 : ℚ),(2011443601841/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2661867606859/10000000000000 : ℚ),(133093380343/500000000000 : ℚ)⟩, ⟨(1868061955003/5000000000000 : ℚ),(3736123910007/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-41622695947669/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (101668800241657/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11215652233580019/36490000000000000 : ℚ), (-1434432785262979/2890000000000000 : ℚ), (-265675196026087/289000000000000 : ℚ)]
            pairSlope := ![(52789868753683/57015625000000 : ℚ), (898079394320361/722500000000000 : ℚ), (649909144892/352783203125 : ℚ)]
            pairLower := ![(2171/4736 : ℚ), (77/134 : ℚ), (1279/1792 : ℚ)]
            pairUpper := ![(49/80 : ℚ), (25/36 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1486524855273/5000000000000 : ℚ),(2973049710547/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4621309101893/10000000000000 : ℚ),(2310654550947/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1170664252173/10000000000000 : ℚ),(585332126087/5000000000000 : ℚ)⟩, ⟨(1089635648213/5000000000000 : ℚ),(2179271296427/10000000000000 : ℚ)⟩, ⟨(3955619258681/10000000000000 : ℚ),(1977809629341/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(649354365433/2500000000000 : ℚ),(2597417461733/10000000000000 : ℚ)⟩, ⟨(3668623525813/10000000000000 : ℚ),(1834311762907/5000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-82323242211459/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (221090116166811/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-283707069703937/1250000000000000 : ℚ), (-11076223211329451/24190000000000000 : ℚ), (-268581587851579/393750000000000 : ℚ)]
            pairSlope := ![(30270742820649/39062500000000 : ℚ), (360184924643257/302375000000000 : ℚ), (37950333913063/24609375000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (313/560 : ℚ), (1037/1664 : ℚ)]
            pairUpper := ![(119/216 : ℚ), (25/37 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2421271829747/10000000000000 : ℚ),(605317957437/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63972834539/156250000000 : ℚ),(4094261410497/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2079036138547/10000000000000 : ℚ),(519759034637/2500000000000 : ℚ)⟩, ⟨(697314476879/2500000000000 : ℚ),(2789257907517/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(999819659351/5000000000000 : ℚ),(1999639318703/10000000000000 : ℚ)⟩, ⟨(346971152327/1000000000000 : ℚ),(3469711523271/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-33019081179669/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (87738791445591/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-281510631524407/1250000000000000 : ℚ), (-11130644487719521/24190000000000000 : ℚ), (-435126396356777/630000000000000 : ℚ)]
            pairSlope := ![(29729773816839/39062500000000 : ℚ), (358177643129691/302375000000000 : ℚ), (7606234445251/4921875000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (313/560 : ℚ), (1037/1664 : ℚ)]
            pairUpper := ![(119/216 : ℚ), (25/37 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1179252899273/5000000000000 : ℚ),(2358505798547/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(398812688389/1000000000000 : ℚ),(3988126883891/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2019434883691/10000000000000 : ℚ),(504858720923/2500000000000 : ℚ)⟩, ⟨(2724080545893/10000000000000 : ℚ),(1362040272947/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(242614269839/1250000000000 : ℚ),(1940914158713/10000000000000 : ℚ)⟩, ⟨(170118007337/500000000000 : ℚ),(3402360146741/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-97657924192809/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (246194539414983/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-380457038389613/1285000000000000 : ℚ), (-11076223211329451/24190000000000000 : ℚ), (-9540222341563439/10490000000000000 : ℚ)]
            pairSlope := ![(18346705245441/20078125000000 : ℚ), (360184924643257/302375000000000 : ℚ), (2351413830909/1280517578125 : ℚ)]
            pairLower := ![(29/64 : ℚ), (313/560 : ℚ), (4775/6656 : ℚ)]
            pairUpper := ![(65/108 : ℚ), (25/37 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1436145944011/5000000000000 : ℚ),(2872291888023/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2279579068657/5000000000000 : ℚ),(911831627463/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(2079036138547/10000000000000 : ℚ),(519759034637/2500000000000 : ℚ)⟩, ⟨(509873196461/1250000000000 : ℚ),(4078985571689/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2538761613701/10000000000000 : ℚ),(1269380806851/5000000000000 : ℚ)⟩, ⟨(346971152327/1000000000000 : ℚ),(3469711523271/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-39293779444847/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (98010935126973/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-758696230608913/2570000000000000 : ℚ), (-11130644487719521/24190000000000000 : ℚ), (-4854949314020779/5245000000000000 : ℚ)]
            pairSlope := ![(36211213067283/40156250000000 : ℚ), (358177643129691/302375000000000 : ℚ), (18946357268579/10244140625000 : ℚ)]
            pairLower := ![(29/64 : ℚ), (313/560 : ℚ), (4775/6656 : ℚ)]
            pairUpper := ![(65/108 : ℚ), (25/37 : ℚ), (7/8 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2806698531773/10000000000000 : ℚ),(1403349265887/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4455042505771/10000000000000 : ℚ),(1113760626443/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(2019434883691/10000000000000 : ℚ),(504858720923/2500000000000 : ℚ)⟩, ⟨(4011808297307/10000000000000 : ℚ),(1002952074327/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(247512081907/1000000000000 : ℚ),(2475120819071/10000000000000 : ℚ)⟩, ⟨(170118007337/500000000000 : ℚ),(3402360146741/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-48974844388773/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (31885023204207/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7168257575291/53750000000000 : ℚ), (-9781690451423/35000000000000 : ℚ), (-7312685617062079/18770000000000000 : ℚ)]
          pairSlope := ![(949352831753/1679687500000 : ℚ), (6030432217/6835937500 : ℚ), (1021173905759/916503906250 : ℚ)]
          pairLower := ![(5/16 : ℚ), (113/256 : ℚ), (103/224 : ℚ)]
          pairUpper := ![(123/256 : ℚ), (303/512 : ℚ), (739/1024 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(360109149917/2500000000000 : ℚ),(1440436599669/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(369039620419/1250000000000 : ℚ),(2952316963353/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1099167531141/10000000000000 : ℚ),(549583765571/5000000000000 : ℚ)⟩, ⟨(306853347823/2500000000000 : ℚ),(1227413391293/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(2425862618881/10000000000000 : ℚ),(1212931309441/5000000000000 : ℚ)⟩, ⟨(259065820127/625000000000 : ℚ),(4145053122033/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-19455336271907/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (2506468276873/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5637388306241/43000000000000 : ℚ), (-42869478372577/154000000000000 : ℚ), (-1466720151706107/3754000000000000 : ℚ)]
          pairSlope := ![(462031567091/839843750000 : ℚ), (261586170459/300781250000 : ℚ), (20281473045561/18330078125000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (113/256 : ℚ), (103/224 : ℚ)]
          pairUpper := ![(123/256 : ℚ), (303/512 : ℚ), (739/1024 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1389666876563/10000000000000 : ℚ),(347416719141/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2848259405537/10000000000000 : ℚ),(1424129702769/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(263782405051/2500000000000 : ℚ),(211025924041/2000000000000 : ℚ)⟩, ⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(2363060472499/10000000000000 : ℚ),(945224189/4000000000 : ℚ)⟩, ⟨(4078000970771/10000000000000 : ℚ),(1019500242693/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-72031430113511/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (203259353209353/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5841641113349/25000000000000 : ℚ), (-70547565807507/177500000000000 : ℚ), (-133321674043011/260000000000000 : ℚ)]
          pairSlope := ![(618299450203/781250000000 : ℚ), (758751597813/693359375000 : ℚ), (5300856718283/4062500000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (265/512 : ℚ), (239/448 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (21/32 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(84742858957/400000000000 : ℚ),(1059285736963/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3764062096469/10000000000000 : ℚ),(376406209647/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1689409628321/10000000000000 : ℚ),(844704814161/5000000000000 : ℚ)⟩, ⟨(1833258447079/10000000000000 : ℚ),(45831461177/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-28819767510559/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (16092694728583/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5799969884989/25000000000000 : ℚ), (-56573452658469/142000000000000 : ℚ), (-268660033953123/520000000000000 : ℚ)]
          pairSlope := ![(607653726683/781250000000 : ℚ), (1505395523051/1386718750000 : ℚ), (10574425916719/8125000000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (265/512 : ℚ), (239/448 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (21/32 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2058554822181/10000000000000 : ℚ),(1029277411091/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(914357655033/2500000000000 : ℚ),(3657430620133/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1634683807269/10000000000000 : ℚ),(163468380727/1000000000000 : ℚ)⟩, ⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (9/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-68400742131581/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (196747076296683/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5629543259831/26562500000000 : ℚ), (-86697016384987/302500000000000 : ℚ), (-32360970828009227/50490000000000000 : ℚ)]
            pairSlope := ![(4975581738807/6640625000000 : ℚ), (211325888589/236328125000 : ℚ), (294061839958523/197226562500000 : ℚ)]
            pairLower := ![(661/1728 : ℚ), (9/20 : ℚ), (533/896 : ℚ)]
            pairUpper := ![(71/128 : ℚ), (303/512 : ℚ), (2701/3328 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12573665833/62500000000 : ℚ),(2011786533281/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(455433046983/1250000000000 : ℚ),(728692875173/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(149350211957/2000000000000 : ℚ),(373375529893/5000000000000 : ℚ)⟩, ⟨(1157907287347/10000000000000 : ℚ),(289476821837/2500000000000 : ℚ)⟩, ⟨(1229990742151/5000000000000 : ℚ),(2459981484303/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(509179173943/2500000000000 : ℚ),(2036716695773/10000000000000 : ℚ)⟩, ⟨(2425862618881/10000000000000 : ℚ),(1212931309441/5000000000000 : ℚ)⟩, ⟨(1138286055011/2000000000000 : ℚ),(355714392191/625000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-27340931123573/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (77810924763407/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1249988757968337/5950000000000000 : ℚ), (-17277911393581/60500000000000 : ℚ), (-32734410240644953/50490000000000000 : ℚ)]
            pairSlope := ![(17089057025811/23242187500000 : ℚ), (156309045803/177246093750 : ℚ), (294423143260519/197226562500000 : ℚ)]
            pairLower := ![(661/1728 : ℚ), (9/20 : ℚ), (533/896 : ℚ)]
            pairUpper := ![(71/128 : ℚ), (303/512 : ℚ), (2701/3328 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(976461825841/5000000000000 : ℚ),(1952923651683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1768430108259/5000000000000 : ℚ),(3536860216519/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(44482455303/625000000000 : ℚ),(711719284849/10000000000000 : ℚ)⟩, ⟨(44503524243/400000000000 : ℚ),(278147026519/2500000000000 : ℚ)⟩, ⟨(59922897767/250000000000 : ℚ),(2396915910681/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩, ⟨(2363060472499/10000000000000 : ℚ),(945224189/4000000000 : ℚ)⟩, ⟨(5632335067389/10000000000000 : ℚ),(563233506739/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-92593139864883/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (238076163553941/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1774248452329639/5470000000000000 : ℚ), (-4049559390457/10000000000000 : ℚ), (-337143933348271/445500000000000 : ℚ)]
            pairSlope := ![(41398990913817/42734375000000 : ℚ), (1451294442881/1312500000000 : ℚ), (286268382316189/174023437500000 : ℚ)]
            pairLower := ![(1613/3456 : ℚ), (21/40 : ℚ), (1165/1792 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (21/32 : ℚ), (175/208 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2723327643083/10000000000000 : ℚ),(680831910771/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4408817843591/10000000000000 : ℚ),(551102230449/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1277802432871/10000000000000 : ℚ),(159725304109/1250000000000 : ℚ)⟩, ⟨(877809190533/5000000000000 : ℚ),(1755618381067/10000000000000 : ℚ)⟩, ⟨(156328221989/500000000000 : ℚ),(3126564439781/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(6272370838859/10000000000000 : ℚ),(313618541943/500000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-37219181398123/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (94685553765407/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1772115944178471/5470000000000000 : ℚ), (-507566177543/1250000000000 : ℚ), (-3420270173986771/4455000000000000 : ℚ)]
            pairSlope := ![(8185181277429/8546875000000 : ℚ), (1440121750133/1312500000000 : ℚ), (287419734978649/174023437500000 : ℚ)]
            pairLower := ![(1613/3456 : ℚ), (21/40 : ℚ), (1165/1792 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (21/32 : ℚ), (175/208 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2658512957007/10000000000000 : ℚ),(166157059813/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2151944403759/5000000000000 : ℚ),(4303888807519/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1230032941271/10000000000000 : ℚ),(153754117659/1250000000000 : ℚ)⟩, ⟨(1699957580187/10000000000000 : ℚ),(424989395047/2500000000000 : ℚ)⟩, ⟨(1529983631089/5000000000000 : ℚ),(3059967262179/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(6218425888317/10000000000000 : ℚ),(3109212944159/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-12917235557531/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (7590617963361/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9561862676079519/47860000000000000 : ℚ), (-766164406587637/2856250000000000 : ℚ), (-4609109251423511/7025000000000000 : ℚ)]
            pairSlope := ![(539389013314107/747812500000000 : ℚ), (38234128590091/44628906250000 : ℚ), (41464852502151/27441406250000 : ℚ)]
            pairLower := ![(985/2624 : ℚ), (113/256 : ℚ), (251/416 : ℚ)]
            pairUpper := ![(381/704 : ℚ), (77/134 : ℚ), (417/512 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1899593464341/10000000000000 : ℚ),(949796732171/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3514174983037/10000000000000 : ℚ),(1757087491519/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(141940220353/2000000000000 : ℚ),(354850550883/5000000000000 : ℚ)⟩, ⟨(1099167531141/10000000000000 : ℚ),(549583765571/5000000000000 : ℚ)⟩, ⟨(2556036524041/10000000000000 : ℚ),(1278018262021/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(952842805111/5000000000000 : ℚ),(1905685610223/10000000000000 : ℚ)⟩, ⟨(2240484802487/10000000000000 : ℚ),(280060600311/1250000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-5157753260063/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (74970071969023/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4733825763160397/23930000000000000 : ℚ), (-6099905448508337/22850000000000000 : ℚ), (-2332072098431289/3512500000000000 : ℚ)]
            pairSlope := ![(264354017809893/373906250000000 : ℚ), (37658746153437/44628906250000 : ℚ), (20765583156929/13720703125000 : ℚ)]
            pairLower := ![(985/2624 : ℚ), (113/256 : ℚ), (251/416 : ℚ)]
            pairUpper := ![(381/704 : ℚ), (77/134 : ℚ), (417/512 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(368410947147/2000000000000 : ℚ),(230256841967/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1703865272023/5000000000000 : ℚ),(3407730544047/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(135154059611/2000000000000 : ℚ),(84471287257/1250000000000 : ℚ)⟩, ⟨(263782405051/2500000000000 : ℚ),(211025924041/2000000000000 : ℚ)⟩, ⟨(2492275652779/10000000000000 : ℚ),(124613782639/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1848071929141/10000000000000 : ℚ),(924035964571/5000000000000 : ℚ)⟩, ⟨(1089635648213/5000000000000 : ℚ),(2179271296427/10000000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-88635930887323/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (231618086993259/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13729177067980299/44185000000000000 : ℚ), (-16420615545997903/42610000000000000 : ℚ), (-1195116073480607/1550000000000000 : ℚ)]
            pairSlope := ![(325284876157373/345195312500000 : ℚ), (89129018763313/83222656250000 : ℚ), (40275032282563/24218750000000 : ℚ)]
            pairLower := ![(2417/5248 : ℚ), (265/512 : ℚ), (547/832 : ℚ)]
            pairUpper := ![(27/44 : ℚ), (43/67 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2606939143743/10000000000000 : ℚ),(40733424121/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(536152979151/1250000000000 : ℚ),(4289223833209/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1232717680291/10000000000000 : ℚ),(308179420073/2500000000000 : ℚ)⟩, ⟨(1689409628321/10000000000000 : ℚ),(844704814161/5000000000000 : ℚ)⟩, ⟨(3222795882537/10000000000000 : ℚ),(1611397941269/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2675222674337/10000000000000 : ℚ),(1337611337169/5000000000000 : ℚ)⟩, ⟨(150984674523/500000000000 : ℚ),(3019693490461/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-35599716375927/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (92042625945127/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5480617385806497/17674000000000000 : ℚ), (-328993178465407/852200000000000 : ℚ), (-242563163158051/310000000000000 : ℚ)]
            pairSlope := ![(128521159124347/138078125000000 : ℚ), (22089666628347/20805664062500 : ℚ), (8089866404711/4843750000000 : ℚ)]
            pairLower := ![(2417/5248 : ℚ), (265/512 : ℚ), (547/832 : ℚ)]
            pairUpper := ![(27/44 : ℚ), (43/67 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2542836883993/10000000000000 : ℚ),(1271418441997/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2091877862389/5000000000000 : ℚ),(4183755724779/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1185844561329/10000000000000 : ℚ),(118584456133/1000000000000 : ℚ)⟩, ⟨(1634683807269/10000000000000 : ℚ),(163468380727/1000000000000 : ℚ)⟩, ⟨(3155920105017/10000000000000 : ℚ),(1577960052509/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1305345557407/5000000000000 : ℚ),(522138222963/2000000000000 : ℚ)⟩, ⟨(2953469874633/10000000000000 : ℚ),(1476734937317/5000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (3/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 2 (5/16 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (5/16 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 0 (9/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-67858262015119/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (195763164543441/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17384498450226243/125890000000000000 : ℚ), (-8718138289968707/39890000000000000 : ℚ), (-48427169692179/50000000000000 : ℚ)]
          pairSlope := ![(14984505746859/24587890625000 : ℚ), (192685611502899/249312500000000 : ℚ), (93649529619/48828125000 : ℚ)]
          pairLower := ![(165/592 : ℚ), (25/67 : ℚ), (23/32 : ℚ)]
          pairUpper := ![(697/1280 : ℚ), (167/288 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1995831235737/10000000000000 : ℚ),(997915617869/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3625243787841/10000000000000 : ℚ),(1812621893921/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19852630457/625000000000 : ℚ),(317642087313/10000000000000 : ℚ)⟩, ⟨(87286296917/1250000000000 : ℚ),(698290375337/10000000000000 : ℚ)⟩, ⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(96879432727/500000000000 : ℚ),(1937588654541/10000000000000 : ℚ)⟩, ⟨(2296015180501/10000000000000 : ℚ),(1148007590251/5000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-27120093398339/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (77410385058919/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4281449718029301/31472500000000000 : ℚ), (-1729909945639479/7978000000000000 : ℚ), (-30844443344491/31250000000000 : ℚ)]
          pairSlope := ![(29259638056091/49175781250000 : ℚ), (473231897430003/623281250000000 : ℚ), (1888975362417/976562500000 : ℚ)]
          pairLower := ![(165/592 : ℚ), (25/67 : ℚ), (23/32 : ℚ)]
          pairUpper := ![(697/1280 : ℚ), (167/288 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1937149528451/10000000000000 : ℚ),(484287382113/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1759326933157/5000000000000 : ℚ),(703730773263/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(297986200763/10000000000000 : ℚ),(74496550191/2500000000000 : ℚ)⟩, ⟨(83088195943/1250000000000 : ℚ),(132941113509/2000000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(1879588257849/10000000000000 : ℚ),(37591765157/200000000000 : ℚ)⟩, ⟨(1117148633573/5000000000000 : ℚ),(2234297267147/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-60186965727621/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (181521091759959/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-859401002958537/7097500000000000 : ℚ), (-285023092604699/1510000000000000 : ℚ), (-777503916894957/797500000000000 : ℚ)]
          pairSlope := ![(249959212485507/443593750000000 : ℚ), (1668440443853/2359375000000 : ℚ), (47972756167271/24921875000000 : ℚ)]
          pairLower := ![(5/19 : ℚ), (7/20 : ℚ), (601/832 : ℚ)]
          pairUpper := ![(301/576 : ℚ), (41/74 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88510243717/500000000000 : ℚ),(1770204874341/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1680750849629/5000000000000 : ℚ),(3361501699259/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(4155545993373/10000000000000 : ℚ),(2077772996687/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(433439854131/2500000000000 : ℚ),(69350376661/400000000000 : ℚ)⟩, ⟨(203044284893/1000000000000 : ℚ),(2030442848931/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-24000819886509/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (71619374846371/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-844655831487911/7097500000000000 : ℚ), (-56408099387749/302000000000000 : ℚ), (-1584847047499579/1595000000000000 : ℚ)]
          pairSlope := ![(243496557774081/443593750000000 : ℚ), (5231597194601/7550000000000 : ℚ), (12096734005369/6230468750000 : ℚ)]
          pairLower := ![(5/19 : ℚ), (7/20 : ℚ), (601/832 : ℚ)]
          pairUpper := ![(301/576 : ℚ), (41/74 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(857172138803/5000000000000 : ℚ),(1714344277607/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(162771306469/500000000000 : ℚ),(3255426129381/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(4088515520333/10000000000000 : ℚ),(2044257760167/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(839201087167/5000000000000 : ℚ),(335680434867/2000000000000 : ℚ)⟩, ⟨(492842764951/2500000000000 : ℚ),(394274211961/2000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-84796275533647/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (225248954046309/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-32630448790257/164000000000000 : ℚ), (-9449380433869447/42710000000000000 : ℚ), (-1776966636423/1250000000000 : ℚ)]
          pairSlope := ![(38565275706981/51250000000000 : ℚ), (1037730248072703/1334687500000000 : ℚ), (3026966636423/1250000000000 : ℚ)]
          pairLower := ![(101/304 : ℚ), (55/146 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(183/304 : ℚ), (167/288 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2494008103929/10000000000000 : ℚ),(249400810393/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4171276926783/10000000000000 : ℚ),(65176201981/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(255199040863/5000000000000 : ℚ),(510398081727/10000000000000 : ℚ)⟩, ⟨(358258543011/5000000000000 : ℚ),(716517086023/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(101605977389/400000000000 : ℚ),(1270074717363/5000000000000 : ℚ)⟩, ⟨(2296015180501/10000000000000 : ℚ),(1148007590251/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-34029638679453/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (89438219701369/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-161730410754181/820000000000000 : ℚ), (-4688362674402083/21355000000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
          pairSlope := ![(37875754710503/51250000000000 : ℚ), (1019608867012581/1334687500000000 : ℚ), (1536683753763/625000000000 : ℚ)]
          pairLower := ![(101/304 : ℚ), (55/146 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(183/304 : ℚ), (167/288 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1215344238551/5000000000000 : ℚ),(2430688477103/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4065373622789/10000000000000 : ℚ),(406537362279/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(483038139557/10000000000000 : ℚ),(241519069779/5000000000000 : ℚ)⟩, ⟨(682381183413/10000000000000 : ℚ),(341190591707/5000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1238249456897/5000000000000 : ℚ),(495299782759/2000000000000 : ℚ)⟩, ⟨(1117148633573/5000000000000 : ℚ),(2234297267147/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (9/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-89020978454759/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (232251101080821/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-156614340978563/645000000000000 : ℚ), (-6816072668516771/33170000000000000 : ℚ), (-1951834717531/1406250000000 : ℚ)]
            pairSlope := ![(105368346179/125976562500 : ℚ), (764830279393929/1036562500000000 : ℚ), (3358084717531/1406250000000 : ℚ)]
            pairLower := ![(1859/4960 : ℚ), (25/67 : ℚ), (55/64 : ℚ)]
            pairUpper := ![(199/320 : ℚ), (151/272 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2618264072197/10000000000000 : ℚ),(1309132036099/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4300946316311/10000000000000 : ℚ),(537618289539/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(706730486201/10000000000000 : ℚ),(353365243101/5000000000000 : ℚ)⟩, ⟨(87286296917/1250000000000 : ℚ),(698290375337/10000000000000 : ℚ)⟩, ⟨(1660478820617/2500000000000 : ℚ),(6641915282469/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2773309662873/10000000000000 : ℚ),(1386654831437/5000000000000 : ℚ)⟩, ⟨(1020637970279/5000000000000 : ℚ),(2041275940559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-7151447404463/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (18460317640457/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-15781592665647/65360000000000 : ℚ), (-1350669386786807/6634000000000000 : ℚ), (-2001973593307/1406250000000 : ℚ)]
            pairSlope := ![(21031721995217/25531250000000 : ℚ), (750247181499017/1036562500000000 : ℚ), (3408223593307/1406250000000 : ℚ)]
            pairLower := ![(1859/4960 : ℚ), (25/67 : ℚ), (55/64 : ℚ)]
            pairUpper := ![(199/320 : ℚ), (151/272 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(510817671747/2000000000000 : ℚ),(159630522421/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4195526736467/10000000000000 : ℚ),(1048881684117/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(336444719051/5000000000000 : ℚ),(672889438103/10000000000000 : ℚ)⟩, ⟨(83088195943/1250000000000 : ℚ),(132941113509/2000000000000 : ℚ)⟩, ⟨(1647944101673/2500000000000 : ℚ),(6591776406693/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2708217373123/10000000000000 : ℚ),(677054343281/2500000000000 : ℚ)⟩, ⟨(39641685767/200000000000 : ℚ),(1982084288351/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-78187831405263/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (42806146709889/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2150850441102663/10379375000000000 : ℚ), (-33848465353601/190000000000000 : ℚ), (-8372755754943/6015625000000 : ℚ)]
            pairSlope := ![(493371795435471/648710937500000 : ℚ), (3215024615867/4750000000000 : ℚ), (14388380754943/6015625000000 : ℚ)]
            pairLower := ![(883/2528 : ℚ), (7/20 : ℚ), (1433/1664 : ℚ)]
            pairUpper := ![(16/27 : ℚ), (25/47 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2299642100153/10000000000000 : ℚ),(1149821050077/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3963532102767/10000000000000 : ℚ),(247720756423/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(584246086103/10000000000000 : ℚ),(73030760763/1250000000000 : ℚ)⟩, ⟨(293733664961/5000000000000 : ℚ),(587467329923/10000000000000 : ℚ)⟩, ⟨(3339802220583/5000000000000 : ℚ),(6679604441167/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2434679449199/10000000000000 : ℚ),(6086698623/25000000000 : ℚ)⟩, ⟨(90937667651/500000000000 : ℚ),(1818753353021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-31330489482317/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (84856273277919/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1706271761425231/8303500000000000 : ℚ), (-301065171682619/1710000000000000 : ℚ), (-368067721213/257812500000 : ℚ)]
            pairSlope := ![(484589732186493/648710937500000 : ℚ), (14156606993123/21375000000000 : ℚ), (625880221213/257812500000 : ℚ)]
            pairLower := ![(883/2528 : ℚ), (7/20 : ℚ), (1433/1664 : ℚ)]
            pairUpper := ![(16/27 : ℚ), (25/47 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1118946052939/5000000000000 : ℚ),(2237892105879/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1928551665407/5000000000000 : ℚ),(771420666163/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(554312909923/10000000000000 : ℚ),(138578227481/2500000000000 : ℚ)⟩, ⟨(278712936037/5000000000000 : ℚ),(22297034883/400000000000 : ℚ)⟩, ⟨(6629875731929/10000000000000 : ℚ),(662987573193/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2371808389291/10000000000000 : ℚ),(592952097323/2500000000000 : ℚ)⟩, ⟨(176224348851/1000000000000 : ℚ),(1762243488511/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (5/8 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 1 (5/8 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 0 (9/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-111899387915733/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (268226856382239/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-15998370694648027/50530000000000000 : ℚ), (-9803810633653/22000000000000 : ℚ), (-11619976987499/10000000000000 : ℚ)]
          pairSlope := ![(1534857508307531/1579062500000000 : ℚ), (405523872802539/343750000000000 : ℚ), (10010405910799/4687500000000 : ℚ)]
          pairLower := ![(513/1184 : ℚ), (25/47 : ℚ), (45/56 : ℚ)]
          pairUpper := ![(25/38 : ℚ), (25/36 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(822789617027/2500000000000 : ℚ),(3291158468109/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2483582003539/5000000000000 : ℚ),(4967164007079/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1045363396963/10000000000000 : ℚ),(261340849241/2500000000000 : ℚ)⟩, ⟨(90937667651/500000000000 : ℚ),(1818753353021/10000000000000 : ℚ)⟩, ⟨(86573732181/156250000000 : ℚ),(1108143771917/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(80716499871/250000000000 : ℚ),(3228659994841/10000000000000 : ℚ)⟩, ⟨(1868061955003/5000000000000 : ℚ),(3736123910007/10000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-45137639568459/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (107051608067723/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-15980038184664201/50530000000000000 : ℚ), (-49245002969287/110000000000000 : ℚ), (-5939684549171/5000000000000 : ℚ)]
          pairSlope := ![(758965848966237/789531250000000 : ℚ), (806398755779169/687500000000000 : ℚ), (20253138751769/9375000000000 : ℚ)]
          pairLower := ![(513/1184 : ℚ), (25/47 : ℚ), (45/56 : ℚ)]
          pairUpper := ![(25/38 : ℚ), (25/36 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3224117112031/10000000000000 : ℚ),(100753659751/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76030971639/156250000000 : ℚ),(4865982184897/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(250637229431/2500000000000 : ℚ),(40101956709/400000000000 : ℚ)⟩, ⟨(176224348851/1000000000000 : ℚ),(1762243488511/10000000000000 : ℚ)⟩, ⟨(5480464117459/10000000000000 : ℚ),(274023205873/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1580884485841/5000000000000 : ℚ),(3161768971683/10000000000000 : ℚ)⟩, ⟨(3668623525813/10000000000000 : ℚ),(1834311762907/5000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-132534316986161/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (298387369769391/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-40742579134957163/97570000000000000 : ℚ), (-9803810633653/22000000000000 : ℚ), (-63585273597/42968750000 : ℚ)]
          pairSlope := ![(1748711237987757/1524531250000000 : ℚ), (405523872802539/343750000000000 : ℚ), (106554023597/42968750000 : ℚ)]
          pairLower := ![(1169/2368 : ℚ), (25/47 : ℚ), (101/112 : ℚ)]
          pairUpper := ![(27/38 : ℚ), (25/36 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77961362933/200000000000 : ℚ),(3898068146651/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2762846016383/5000000000000 : ℚ),(5525692032767/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1486854923877/10000000000000 : ℚ),(743427461939/5000000000000 : ℚ)⟩, ⟨(90937667651/500000000000 : ℚ),(1818753353021/10000000000000 : ℚ)⟩, ⟨(7564479460639/10000000000000 : ℚ),(47277996629/62500000000 : ℚ)⟩]
          upperPowers := ![⟨(496794141087/1250000000000 : ℚ),(3974353128697/10000000000000 : ℚ)⟩, ⟨(1868061955003/5000000000000 : ℚ),(3736123910007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-429032890639/640000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (119462746400899/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-20447687420744549/48785000000000000 : ℚ), (-49245002969287/110000000000000 : ℚ), (-10446638826849/6875000000000 : ℚ)]
          pairSlope := ![(1737623751229027/1524531250000000 : ℚ), (806398755779169/687500000000000 : ℚ), (17321638826849/6875000000000 : ℚ)]
          pairLower := ![(1169/2368 : ℚ), (25/47 : ℚ), (101/112 : ℚ)]
          pairUpper := ![(27/38 : ℚ), (25/36 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(153226032371/400000000000 : ℚ),(957662702319/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1357531209101/2500000000000 : ℚ),(1086024967281/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(89705744187/625000000000 : ℚ),(1435291906993/10000000000000 : ℚ)⟩, ⟨(176224348851/1000000000000 : ℚ),(1762243488511/10000000000000 : ℚ)⟩, ⟨(940685020949/1250000000000 : ℚ),(7525480167593/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3907018437901/10000000000000 : ℚ),(1953509218951/5000000000000 : ℚ)⟩, ⟨(3668623525813/10000000000000 : ℚ),(1834311762907/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-20126574593777/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (250890369107733/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-897208357782199/3110000000000000 : ℚ), (-4028118177685207/11300000000000000 : ℚ), (-8068936609033/6337890625000 : ℚ)]
          pairSlope := ![(569116755477059/622000000000000 : ℚ), (2873594090579859/2825000000000000 : ℚ), (14406827234033/6337890625000 : ℚ)]
          pairLower := ![(8/19 : ℚ), (149/292 : ℚ), (2679/3328 : ℚ)]
          pairUpper := ![(98/155 : ℚ), (91/148 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(739947595359/2500000000000 : ℚ),(2959790381437/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4646117946439/10000000000000 : ℚ),(116152948661/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(96762758863/1000000000000 : ℚ),(967627588631/10000000000000 : ℚ)⟩, ⟨(1625807886111/10000000000000 : ℚ),(50806496441/312500000000 : ℚ)⟩, ⟨(1113426016367/2000000000000 : ℚ),(1391782520459/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(725028081773/2500000000000 : ℚ),(2900112327093/10000000000000 : ℚ)⟩, ⟨(268970795667/1000000000000 : ℚ),(2689707956671/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-8102658253877/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (99935881510971/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-447295917099783/1555000000000000 : ℚ), (-2014578735778001/5650000000000000 : ℚ), (-16528243789839/12675781250000 : ℚ)]
          pairSlope := ![(35113964613737/38875000000000 : ℚ), (1422163832991477/1412500000000000 : ℚ), (29204025039839/12675781250000 : ℚ)]
          pairLower := ![(8/19 : ℚ), (149/292 : ℚ), (2679/3328 : ℚ)]
          pairUpper := ![(98/155 : ℚ), (91/148 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72345162981/250000000000 : ℚ),(2893806519241/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113563501717/250000000000 : ℚ),(4542540068681/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(926669910813/10000000000000 : ℚ),(463334955407/5000000000000 : ℚ)⟩, ⟨(1572024812799/10000000000000 : ℚ),(245628877/1562500000 : ℚ)⟩, ⟨(5507073070793/10000000000000 : ℚ),(2753536535397/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2834389550269/10000000000000 : ℚ),(283438955027/1000000000000 : ℚ)⟩, ⟨(2625089479953/10000000000000 : ℚ),(1312544739977/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-124923821552603/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (287481304050363/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-240534300593897/590000000000000 : ℚ), (-10178241664743899/21310000000000000 : ℚ), (-29094935205239/21894531250000 : ℚ)]
          pairSlope := ![(66266240215627/59000000000000 : ℚ), (812714107588591/665937500000000 : ℚ), (50989466455239/21894531250000 : ℚ)]
          pairLower := ![(1/2 : ℚ), (337/584 : ℚ), (5535/6656 : ℚ)]
          pairUpper := ![(107/155 : ℚ), (25/37 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3674230045663/10000000000000 : ℚ),(114819688927/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(332732990799/625000000000 : ℚ),(1064745570557/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(1133068195853/5000000000000 : ℚ),(2266136391707/10000000000000 : ℚ)⟩, ⟨(1519433337399/2500000000000 : ℚ),(6077733349597/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1838275584399/5000000000000 : ℚ),(3676551168799/10000000000000 : ℚ)⟩, ⟨(346971152327/1000000000000 : ℚ),(3469711523271/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-50494247545543/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (114970402581881/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-30161282336413/73750000000000 : ℚ), (-10235601689320129/21310000000000000 : ℚ), (-7455042641311/5473632812500 : ℚ)]
          pairSlope := ![(32899428342279/29500000000000 : ℚ), (1617457882487331/1331875000000000 : ℚ), (12928675453811/5473632812500 : ℚ)]
          pairLower := ![(1/2 : ℚ), (337/584 : ℚ), (5535/6656 : ℚ)]
          pairUpper := ![(107/155 : ℚ), (25/37 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3606731967537/10000000000000 : ℚ),(1803365983769/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1045185478017/2000000000000 : ℚ),(2612963695043/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(1102343389739/5000000000000 : ℚ),(2204686779479/10000000000000 : ℚ)⟩, ⟨(6021946014211/10000000000000 : ℚ),(1505486503553/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3609052657771/10000000000000 : ℚ),(902263164443/2500000000000 : ℚ)⟩, ⟨(170118007337/500000000000 : ℚ),(3402360146741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 0 (9/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-96378829193369/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (244159291453743/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9427014805910767/32397500000000000 : ℚ), (-7002171844100481/19745000000000000 : ℚ), (-68812363941415693/63725000000000000 : ℚ)]
            pairSlope := ![(22961832707063/25310546875000 : ℚ), (1251914807939161/1234062500000000 : ℚ), (63483118101767/31115722656250 : ℚ)]
            pairLower := ![(2199/4960 : ℚ), (34/67 : ℚ), (349/448 : ℚ)]
            pairUpper := ![(1553/2560 : ℚ), (335/544 : ℚ), (12191/13312 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1417335723431/5000000000000 : ℚ),(2834671446863/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2260734180127/5000000000000 : ℚ),(904293672051/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1112263262043/10000000000000 : ℚ),(278065815511/2500000000000 : ℚ)⟩, ⟨(1601736634357/10000000000000 : ℚ),(800868317179/5000000000000 : ℚ)⟩, ⟨(5095396858613/10000000000000 : ℚ),(2547698429307/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2593671823789/10000000000000 : ℚ),(259367182379/1000000000000 : ℚ)⟩, ⟨(337608959007/1250000000000 : ℚ),(2700871672057/10000000000000 : ℚ)⟩, ⟨(7885863588361/10000000000000 : ℚ),(3942931794181/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-1550786164747/3200000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (97176966660191/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3758985489550337/12959000000000000 : ℚ), (-14006828578554861/39490000000000000 : ℚ), (-140507902885733779/127450000000000000 : ℚ)]
            pairSlope := ![(45313378588729/50621093750000 : ℚ), (1239078329547251/1234062500000000 : ℚ), (256536613688537/124462890625000 : ℚ)]
            pairLower := ![(2199/4960 : ℚ), (34/67 : ℚ), (349/448 : ℚ)]
            pairUpper := ![(1553/2560 : ℚ), (335/544 : ℚ), (12191/13312 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110770440339/400000000000 : ℚ),(692315252119/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(441713484819/1000000000000 : ℚ),(4417134848191/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1067934877753/10000000000000 : ℚ),(533967438877/5000000000000 : ℚ)⟩, ⟨(774161053023/5000000000000 : ℚ),(1548322106047/10000000000000 : ℚ)⟩, ⟨(1258042735629/2500000000000 : ℚ),(5032170942517/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(79051773991/312500000000 : ℚ),(2529656767713/10000000000000 : ℚ)⟩, ⟨(527237437811/2000000000000 : ℚ),(41190424829/156250000000 : ℚ)⟩, ⟨(7851254609423/10000000000000 : ℚ),(490703413089/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-24150140563667/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (281396730386583/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-303818316713131/741500000000000 : ℚ), (-137963349357727/290000000000000 : ℚ), (-16181344267732297/13970000000000000 : ℚ)]
            pairSlope := ![(25889678180643/23171875000000 : ℚ), (176581901015609/145000000000000 : ℚ), (116188987260983/54570312500000 : ℚ)]
            pairLower := ![(5151/9920 : ℚ), (77/134 : ℚ), (725/896 : ℚ)]
            pairUpper := ![(107/160 : ℚ), (23/34 : ℚ), (773/832 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3551491259361/10000000000000 : ℚ),(1775745629681/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2605525281357/5000000000000 : ℚ),(1042210112543/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1704220047741/10000000000000 : ℚ),(852110023871/5000000000000 : ℚ)⟩, ⟨(2240484802487/10000000000000 : ℚ),(280060600311/1250000000000 : ℚ)⟩, ⟨(1411305390487/2500000000000 : ℚ),(5645221561949/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3374521865847/10000000000000 : ℚ),(421815233231/1250000000000 : ℚ)⟩, ⟨(696148796867/2000000000000 : ℚ),(217546499021/625000000000 : ℚ)⟩, ⟨(4099412838787/5000000000000 : ℚ),(327953027103/400000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-1951070894613/3200000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (112466256876809/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6094644338470697/14830000000000000 : ℚ), (-1109856196662681/2320000000000000 : ℚ), (-16541140639990359/13970000000000000 : ℚ)]
            pairSlope := ![(2569951186983/2317187500000 : ℚ), (281129761579379/232000000000000 : ℚ), (29381234338911/13642578125000 : ℚ)]
            pairLower := ![(5151/9920 : ℚ), (77/134 : ℚ), (725/896 : ℚ)]
            pairUpper := ![(107/160 : ℚ), (23/34 : ℚ), (773/832 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69681103379/200000000000 : ℚ),(3484055168951/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5112102585309/10000000000000 : ℚ),(511210258531/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41232025749/250000000000 : ℚ),(1649281029961/10000000000000 : ℚ)⟩, ⟨(1089635648213/5000000000000 : ℚ),(2179271296427/10000000000000 : ℚ)⟩, ⟨(1396440706763/2500000000000 : ℚ),(5585762827053/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(165365702691/500000000000 : ℚ),(3307314053821/10000000000000 : ℚ)⟩, ⟨(3413379117231/10000000000000 : ℚ),(213336194827/625000000000 : ℚ)⟩, ⟨(408436424161/500000000000 : ℚ),(8168728483221/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-119632787449101/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (279753605534097/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13160905208209307/32670000000000000 : ℚ), (-7002171844100481/19745000000000000 : ℚ), (-468257214001/322265625000 : ℚ)]
            pairSlope := ![(11320350665999/10209375000000 : ℚ), (1251914807939161/1234062500000000 : ℚ), (790522839001/322265625000 : ℚ)]
            pairLower := ![(5047/9920 : ℚ), (34/67 : ℚ), (797/896 : ℚ)]
            pairUpper := ![(431/640 : ℚ), (335/544 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87965284889/250000000000 : ℚ),(3518611395561/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1036124464941/2000000000000 : ℚ),(2590311162353/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(201612948471/1250000000000 : ℚ),(1612903587769/10000000000000 : ℚ)⟩, ⟨(1601736634357/10000000000000 : ℚ),(800868317179/5000000000000 : ℚ)⟩, ⟨(7289635980567/10000000000000 : ℚ),(911204497571/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(3438766598413/10000000000000 : ℚ),(1719383299207/5000000000000 : ℚ)⟩, ⟨(337608959007/1250000000000 : ℚ),(2700871672057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-48316871841067/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (111790289836291/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13197444137641153/32670000000000000 : ℚ), (-14006828578554861/39490000000000000 : ℚ), (-461441189983/309375000000 : ℚ)]
            pairSlope := ![(56176316988173/51046875000000 : ℚ), (1239078329547251/1234062500000000 : ℚ), (770816189983/309375000000 : ℚ)]
            pairLower := ![(5047/9920 : ℚ), (34/67 : ℚ), (797/896 : ℚ)]
            pairUpper := ![(431/640 : ℚ), (335/544 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3451205131503/10000000000000 : ℚ),(215700320719/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254068840537/500000000000 : ℚ),(5081376810741/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(779658636273/5000000000000 : ℚ),(1559317272547/10000000000000 : ℚ)⟩, ⟨(774161053023/5000000000000 : ℚ),(1548322106047/10000000000000 : ℚ)⟩, ⟨(3623542517887/5000000000000 : ℚ),(289883401431/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(3371456530229/10000000000000 : ℚ),(337145653023/1000000000000 : ℚ)⟩, ⟨(527237437811/2000000000000 : ℚ),(41190424829/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-143293413094213/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (62683544110113/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3108203146067731/5922000000000000 : ℚ), (-137963349357727/290000000000000 : ℚ), (-9925438535113/6679687500000 : ℚ)]
            pairSlope := ![(60274954110121/46265625000000 : ℚ), (176581901015609/145000000000000 : ℚ), (16605126035113/6679687500000 : ℚ)]
            pairLower := ![(11423/19840 : ℚ), (77/134 : ℚ), (1621/1792 : ℚ)]
            pairUpper := ![(29/40 : ℚ), (23/34 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1053628037457/2500000000000 : ℚ),(4214512149829/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5804031862047/10000000000000 : ℚ),(181375995689/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(2252391990057/10000000000000 : ℚ),(1126195995029/5000000000000 : ℚ)⟩, ⟨(2240484802487/10000000000000 : ℚ),(280060600311/1250000000000 : ℚ)⟩, ⟨(95347989223/125000000000 : ℚ),(7627839137841/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(696148796867/2000000000000 : ℚ),(217546499021/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-58066576553773/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (25132363964081/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-652434759876749/1233750000000000 : ℚ), (-1109856196662681/2320000000000000 : ℚ), (-637032154561/417480468750 : ℚ)]
            pairSlope := ![(20033610677351/15421875000000 : ℚ), (281129761579379/232000000000000 : ℚ), (1054512623311/417480468750 : ℚ)]
            pairLower := ![(11423/19840 : ℚ), (77/134 : ℚ), (1621/1792 : ℚ)]
            pairUpper := ![(29/40 : ℚ), (23/34 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2073806305491/5000000000000 : ℚ),(4147612610983/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5711900900927/10000000000000 : ℚ),(89248451577/156250000000 : ℚ)⟩]
            lowerPowers := ![⟨(547767054923/2500000000000 : ℚ),(2191068219693/10000000000000 : ℚ)⟩, ⟨(1089635648213/5000000000000 : ℚ),(2179271296427/10000000000000 : ℚ)⟩, ⟨(7589685432431/10000000000000 : ℚ),(474355339527/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(3413379117231/10000000000000 : ℚ),(213336194827/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-88686889300971/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (231701920472241/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-38384292727998239/143510000000000000 : ℚ), (-376938319481277/1167500000000000 : ℚ), (-9735082728681241/8962500000000000 : ℚ)]
            pairSlope := ![(964433232722241/1121171875000000 : ℚ), (13959166225417/14593750000000 : ℚ), (17919731861551/8752441406250 : ℚ)]
            pairLower := ![(1087/2528 : ℚ), (137/280 : ℚ), (1301/1664 : ℚ)]
            pairUpper := ![(677/1152 : ℚ), (28/47 : ℚ), (1877/2048 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(521687584123/2000000000000 : ℚ),(326054740077/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4290776305041/10000000000000 : ℚ),(2145388152521/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(512025612101/5000000000000 : ℚ),(1024051224203/10000000000000 : ℚ)⟩, ⟨(1451506037803/10000000000000 : ℚ),(362876509451/2500000000000 : ℚ)⟩, ⟨(5145584700539/10000000000000 : ℚ),(257279235027/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2380497402433/10000000000000 : ℚ),(1190248701217/5000000000000 : ℚ)⟩, ⟨(493960775591/2000000000000 : ℚ),(617450969489/2500000000000 : ℚ)⟩, ⟨(7902466525393/10000000000000 : ℚ),(3951233262697/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-35620562430429/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (92076920522741/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3820415558537671/14351000000000000 : ℚ), (-1505413204751319/4670000000000000 : ℚ), (-3976023488501899/3585000000000000 : ℚ)]
            pairSlope := ![(950126451024267/1121171875000000 : ℚ), (110337759474887/116750000000000 : ℚ), (3621062416283/1750488281250 : ℚ)]
            pairLower := ![(1087/2528 : ℚ), (137/280 : ℚ), (1301/1664 : ℚ)]
            pairUpper := ![(677/1152 : ℚ), (28/47 : ℚ), (1877/2048 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1272162943943/5000000000000 : ℚ),(2544325887887/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(837062913843/2000000000000 : ℚ),(4087221259/9765625000 : ℚ)⟩]
            lowerPowers := ![⟨(981735068793/10000000000000 : ℚ),(490867534397/5000000000000 : ℚ)⟩, ⟨(1400544697093/10000000000000 : ℚ),(700272348547/5000000000000 : ℚ)⟩, ⟨(5082658493041/10000000000000 : ℚ),(2541329246521/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(231805919119/1000000000000 : ℚ),(2318059191191/10000000000000 : ℚ)⟩, ⟨(1203332042201/5000000000000 : ℚ),(2406664084403/10000000000000 : ℚ)⟩, ⟨(7868091120951/10000000000000 : ℚ),(983511390119/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-22628102449543/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (270096188855589/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-906932569665959/2357500000000000 : ℚ), (-11732885691177359/26490000000000000 : ℚ), (-304962611193427/262000000000000 : ℚ)]
            pairSlope := ![(19773794166183/18417968750000 : ℚ), (385564750656029/331125000000000 : ℚ), (10927462231023/5117187500000 : ℚ)]
            pairLower := ![(2567/5056 : ℚ), (313/560 : ℚ), (2701/3328 : ℚ)]
            pairUpper := ![(47/72 : ℚ), (31/47 : ℚ), (119/128 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3327662124931/10000000000000 : ℚ),(831915531233/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5001781275103/10000000000000 : ℚ),(156305664847/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(1603875927651/10000000000000 : ℚ),(400968981913/2500000000000 : ℚ)⟩, ⟨(2079036138547/10000000000000 : ℚ),(519759034637/2500000000000 : ℚ)⟩, ⟨(1138286055011/2000000000000 : ℚ),(355714392191/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(3161305566619/10000000000000 : ℚ),(158065278331/500000000000 : ℚ)⟩, ⟨(406370683981/1250000000000 : ℚ),(3250965471849/10000000000000 : ℚ)⟩, ⟨(513322020523/625000000000 : ℚ),(8213152328369/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-45647603888037/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (107819696140761/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-25440655904113803/66010000000000000 : ℚ), (-11782702935885859/26490000000000000 : ℚ), (-389713314162379/327500000000000 : ℚ)]
            pairSlope := ![(1097907151359393/1031406250000000 : ℚ), (383147928432913/331125000000000 : ℚ), (5527019429139/2558593750000 : ℚ)]
            pairLower := ![(2567/5056 : ℚ), (313/560 : ℚ), (2701/3328 : ℚ)]
            pairUpper := ![(47/72 : ℚ), (31/47 : ℚ), (119/128 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1630271567429/5000000000000 : ℚ),(3260543134859/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39207162233/80000000000 : ℚ),(2450447639563/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(310085675977/2000000000000 : ℚ),(775214189943/5000000000000 : ℚ)⟩, ⟨(2019434883691/10000000000000 : ℚ),(504858720923/2500000000000 : ℚ)⟩, ⟨(5632335067389/10000000000000 : ℚ),(563233506739/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(773650397137/2500000000000 : ℚ),(3094601588549/10000000000000 : ℚ)⟩, ⟨(796004563197/2500000000000 : ℚ),(3184018252789/10000000000000 : ℚ)⟩, ⟨(8183267111607/10000000000000 : ℚ),(1022908388951/1250000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-108817224759611/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (263551086613053/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5633229876811349/15545000000000000 : ℚ), (-376938319481277/1167500000000000 : ℚ), (-6882341122771/4726562500000 : ℚ)]
            pairSlope := ![(3528205788240423/3400468750000000 : ℚ), (13959166225417/14593750000000 : ℚ), (11608903622771/4726562500000 : ℚ)]
            pairLower := ![(2471/5056 : ℚ), (137/280 : ℚ), (2965/3328 : ℚ)]
            pairUpper := ![(35/54 : ℚ), (28/47 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(128020264423/400000000000 : ℚ),(200031663161/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4880575678019/10000000000000 : ℚ),(244028783901/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(723514668953/5000000000000 : ℚ),(1447029337907/10000000000000 : ℚ)⟩, ⟨(1451506037803/10000000000000 : ℚ),(362876509451/2500000000000 : ℚ)⟩, ⟨(3660511120449/5000000000000 : ℚ),(7321022240899/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3101134255037/10000000000000 : ℚ),(1550567127519/5000000000000 : ℚ)⟩, ⟨(493960775591/2000000000000 : ℚ),(617450969489/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-43871668152743/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (105131077604157/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5637842170151627/15545000000000000 : ℚ), (-1505413204751319/4670000000000000 : ℚ), (-5298759763129/3544921875000 : ℚ)]
            pairSlope := ![(3494866026931947/3400468750000000 : ℚ), (110337759474887/116750000000000 : ℚ), (8843681638129/3544921875000 : ℚ)]
            pairLower := ![(2471/5056 : ℚ), (137/280 : ℚ), (2965/3328 : ℚ)]
            pairUpper := ![(35/54 : ℚ), (28/47 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3133690582337/10000000000000 : ℚ),(1566845291169/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4778685345643/10000000000000 : ℚ),(1194671336411/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(698072652737/5000000000000 : ℚ),(55845812219/400000000000 : ℚ)⟩, ⟨(1400544697093/10000000000000 : ℚ),(700272348547/5000000000000 : ℚ)⟩, ⟨(7278867188267/10000000000000 : ℚ),(1819716797067/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3034619767233/10000000000000 : ℚ),(1517309883617/5000000000000 : ℚ)⟩, ⟨(1203332042201/5000000000000 : ℚ),(2406664084403/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-132887563841829/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (59777573336523/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4796847852072553/9914750000000000 : ℚ), (-11732885691177359/26490000000000000 : ℚ), (-9114741112799/6123046875000 : ℚ)]
            pairSlope := ![(3835061877547161/3098359375000000 : ℚ), (385564750656029/331125000000000 : ℚ), (15237787987799/6123046875000 : ℚ)]
            pairLower := ![(5647/10112 : ℚ), (313/560 : ℚ), (6029/6656 : ℚ)]
            pairUpper := ![(19/27 : ℚ), (31/47 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977114440013/2500000000000 : ℚ),(3908457760053/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2767480247061/5000000000000 : ℚ),(5534960494123/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1037093629833/5000000000000 : ℚ),(2074187259667/10000000000000 : ℚ)⟩, ⟨(2079036138547/10000000000000 : ℚ),(519759034637/2500000000000 : ℚ)⟩, ⟨(7655724924953/10000000000000 : ℚ),(3827862462477/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3872153446983/10000000000000 : ℚ),(484019180873/1250000000000 : ℚ)⟩, ⟨(406370683981/1250000000000 : ℚ),(3250965471849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-53774700878343/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (119669024583251/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-193032635761248673/396590000000000000 : ℚ), (-11782702935885859/26490000000000000 : ℚ), (-18720601574617/12246093750000 : ℚ)]
            pairSlope := ![(3818232980885457/3098359375000000 : ℚ), (383147928432913/331125000000000 : ℚ), (30966695324617/12246093750000 : ℚ)]
            pairLower := ![(5647/10112 : ℚ), (313/560 : ℚ), (6029/6656 : ℚ)]
            pairUpper := ![(19/27 : ℚ), (31/47 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3841050062737/10000000000000 : ℚ),(1920525031369/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(271975055871/500000000000 : ℚ),(5439501117421/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2014637894991/10000000000000 : ℚ),(125914868437/625000000000 : ℚ)⟩, ⟨(2019434883691/10000000000000 : ℚ),(504858720923/2500000000000 : ℚ)⟩, ⟨(761794651349/1000000000000 : ℚ),(7617946513491/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(190235715211/500000000000 : ℚ),(3804714304221/10000000000000 : ℚ)⟩, ⟨(796004563197/2500000000000 : ℚ),(3184018252789/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 2 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (5/16 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 3 (3/4 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 0 (9/16 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-2096092541111/8000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (33272360787573/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3860725065103/27500000000000 : ℚ), (-166865910130981/1390000000000000 : ℚ), (-423487314752937/522500000000000 : ℚ)]
          pairSlope := ![(16731916735599/28144531250000 : ℚ), (431099441063/814453125000 : ℚ), (9850808496737/5714843750000 : ℚ)]
          pairLower := ![(131/432 : ℚ), (3/10 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(131/256 : ℚ), (237/512 : ℚ), (5831/6656 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1541244515521/10000000000000 : ℚ),(770622257761/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3080774146997/10000000000000 : ℚ),(1540387073499/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(398865415851/10000000000000 : ℚ),(99716353963/2500000000000 : ℚ)⟩, ⟨(24216278639/625000000000 : ℚ),(15498418329/400000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(24993186807/200000000000 : ℚ),(1249659340351/10000000000000 : ℚ)⟩, ⟨(1748921330673/2500000000000 : ℚ),(6995685322693/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-20842996903677/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (65470118369601/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-138209858873/1000000000000 : ℚ), (-16372066308659/139000000000000 : ℚ), (-1720833801703551/2090000000000000 : ℚ)]
          pairSlope := ![(59327879571/102343750000 : ℚ), (837621894127/1628906250000 : ℚ), (707473327899/408203125000 : ℚ)]
          pairLower := ![(131/432 : ℚ), (3/10 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(131/256 : ℚ), (237/512 : ℚ), (5831/6656 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(744392746559/5000000000000 : ℚ),(1488785493119/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(595182894269/2000000000000 : ℚ),(1487957235673/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(375764509669/10000000000000 : ℚ),(37576450967/1000000000000 : ℚ)⟩, ⟨(364824041797/10000000000000 : ℚ),(182412020899/5000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(300611483981/2500000000000 : ℚ),(48097837437/400000000000 : ℚ)⟩, ⟨(694955109593/1000000000000 : ℚ),(6949551095931/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-69979906144297/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (199594935561087/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1442890847451593/6650000000000000 : ℚ), (-25010444272753/130000000000000 : ℚ), (-41072543187638709/46090000000000000 : ℚ)]
          pairSlope := ![(39764412033561/51953125000000 : ℚ), (106910282993/152343750000 : ℚ), (8200647142051/4500976562500 : ℚ)]
          pairLower := ![(653/1728 : ℚ), (3/8 : ℚ), (621/896 : ℚ)]
          pairUpper := ![(73/128 : ℚ), (135/256 : ℚ), (2965/3328 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1029116266827/5000000000000 : ℚ),(411646506731/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(369620251039/1000000000000 : ℚ),(3696202510391/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36129961667/500000000000 : ℚ),(722599233341/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1858171089229/5000000000000 : ℚ),(3716342178459/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(444215059117/2500000000000 : ℚ),(1776860236469/10000000000000 : ℚ)⟩, ⟨(3660511120449/5000000000000 : ℚ),(7321022240899/10000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-27983975271599/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (15794117630269/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1431146287234073/6650000000000000 : ℚ), (-1237212798493/6500000000000 : ℚ), (-41792906048713353/46090000000000000 : ℚ)]
          pairSlope := ![(19524900631113/25976562500000 : ℚ), (6543899402/9521484375 : ℚ), (330332433036333/180039062500000 : ℚ)]
          pairLower := ![(653/1728 : ℚ), (3/8 : ℚ), (621/896 : ℚ)]
          pairUpper := ![(73/128 : ℚ), (135/256 : ℚ), (2965/3328 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1998855376541/10000000000000 : ℚ),(999427688271/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3589572188697/10000000000000 : ℚ),(1794786094349/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(344140648653/5000000000000 : ℚ),(688281297307/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(912210112901/2500000000000 : ℚ),(729768090321/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(1720909209579/10000000000000 : ℚ),(86045460479/500000000000 : ℚ)⟩, ⟨(7278867188267/10000000000000 : ℚ),(1819716797067/2500000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-46343554020653/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (153977007703833/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-13884075355381381/115470000000000000 : ℚ), (-138295591833187/1297000000000000 : ℚ), (-5885634897666927/7137500000000000 : ℚ)]
          pairSlope := ![(243666481873463/451054687500000 : ℚ), (24831670976089/50664062500000 : ℚ), (48532852512157/27880859375000 : ℚ)]
          pairLower := ![(187/656 : ℚ), (37/128 : ℚ), (69/104 : ℚ)]
          pairUpper := ![(683/1408 : ℚ), (59/134 : ℚ), (899/1024 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170380713311/1250000000000 : ℚ),(1363045706489/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2851426068589/10000000000000 : ℚ),(285142606859/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(21096576689/625000000000 : ℚ),(13501809081/400000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(3302954026907/10000000000000 : ℚ),(825738506727/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(5672424489/40000000000 : ℚ),(1418106122251/10000000000000 : ℚ)⟩, ⟨(1091735608961/10000000000000 : ℚ),(545867804481/5000000000000 : ℚ)⟩, ⟨(1759062593499/2500000000000 : ℚ),(7036250373997/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-18391233991701/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (60458478251611/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6814987513495543/57735000000000000 : ℚ), (-1353829273445211/12970000000000000 : ℚ), (-23923144762719431/28550000000000000 : ℚ)]
          pairSlope := ![(47387172956783/90210937500000 : ℚ), (48136884935797/101328125000000 : ℚ), (48811234080739/27880859375000 : ℚ)]
          pairLower := ![(187/656 : ℚ), (37/128 : ℚ), (69/104 : ℚ)]
          pairUpper := ![(683/1408 : ℚ), (59/134 : ℚ), (899/1024 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(656829785417/5000000000000 : ℚ),(262731914167/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13740563239/50000000000 : ℚ),(2748112647801/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(317014304901/10000000000000 : ℚ),(158507152451/5000000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(1617943385231/5000000000000 : ℚ),(3235886770463/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1367727674231/10000000000000 : ℚ),(170965959279/1250000000000 : ℚ)⟩, ⟨(261965949541/2500000000000 : ℚ),(209572759633/2000000000000 : ℚ)⟩, ⟨(1398119416873/2000000000000 : ℚ),(3495298542183/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-63483221272043/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (187718518251783/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-93920023198277/486000000000000 : ℚ), (-252786863852443/1435000000000000 : ℚ), (-11620682213657811/12850000000000000 : ℚ)]
          pairSlope := ![(27026453428007/37968750000000 : ℚ), (63157454588181/95292968750000 : ℚ), (46116820580233/25097656250000 : ℚ)]
          pairLower := ![(949/2624 : ℚ), (187/512 : ℚ), (291/416 : ℚ)]
          pairUpper := ![(35/64 : ℚ), (34/67 : ℚ), (457/512 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1867153566823/10000000000000 : ℚ),(233394195853/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1738134428257/5000000000000 : ℚ),(695253771303/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(128364941233/2000000000000 : ℚ),(320912353083/5000000000000 : ℚ)⟩, ⟨(329544029207/5000000000000 : ℚ),(131817611683/2000000000000 : ℚ)⟩, ⟨(95257479563/250000000000 : ℚ),(3810299182521/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩, ⟨(1601736634357/10000000000000 : ℚ),(800868317179/5000000000000 : ℚ)⟩, ⟨(7357746919461/10000000000000 : ℚ),(3678873459731/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-25340279940833/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (74137745047333/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-929568408334247/4860000000000000 : ℚ), (-499354371440607/2870000000000000 : ℚ), (-11827467724030771/12850000000000000 : ℚ)]
          pairSlope := ![(52968611941999/75937500000000 : ℚ), (61747488929393/95292968750000 : ℚ), (46452084545503/25097656250000 : ℚ)]
          pairLower := ![(949/2624 : ℚ), (187/512 : ℚ), (291/416 : ℚ)]
          pairUpper := ![(35/64 : ℚ), (34/67 : ℚ), (457/512 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(452504998943/2500000000000 : ℚ),(1810019995773/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3369897502151/10000000000000 : ℚ),(421237187769/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(610002408473/10000000000000 : ℚ),(305001204237/5000000000000 : ℚ)⟩, ⟨(626717793667/10000000000000 : ℚ),(156679448417/2500000000000 : ℚ)⟩, ⟨(467852628191/1250000000000 : ℚ),(3742821025529/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩, ⟨(774161053023/5000000000000 : ℚ),(1548322106047/10000000000000 : ℚ)⟩, ⟨(7316058298259/10000000000000 : ℚ),(365802914913/500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 0 (9/16 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-87582462192063/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (229880968297731/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1337759797383753/4990000000000000 : ℚ), (-1293782203123819/7671250000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
          pairSlope := ![(8645739764571/9746093750000 : ℚ), (157443325157043/239726562500000 : ℚ), (3679124711111/1562500000000 : ℚ)]
          pairLower := ![(113/288 : ℚ), (43/127 : ℚ), (27/32 : ℚ)]
          pairUpper := ![(215/336 : ℚ), (135/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2575954770353/10000000000000 : ℚ),(1287977385177/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1064263742119/2500000000000 : ℚ),(4257054968477/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7997460071/100000000000 : ℚ),(799746007101/10000000000000 : ℚ)⟩, ⟨(537149014759/10000000000000 : ℚ),(13428725369/250000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(748872359843/2500000000000 : ℚ),(2995489439373/10000000000000 : ℚ)⟩, ⟨(444215059117/2500000000000 : ℚ),(1776860236469/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-7033762716671/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (91332088233727/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-666300141304887/2495000000000000 : ℚ), (-1021977153678463/6137000000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
          pairSlope := ![(34117075419777/38984375000000 : ℚ), (76966634651767/119863281250000 : ℚ), (3732592816247/1562500000000 : ℚ)]
          pairLower := ![(113/288 : ℚ), (43/127 : ℚ), (27/32 : ℚ)]
          pairUpper := ![(215/336 : ℚ), (135/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(502411622619/2000000000000 : ℚ),(314007264137/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2075729278039/5000000000000 : ℚ),(4151458556079/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(763196514417/10000000000000 : ℚ),(381598257209/5000000000000 : ℚ)⟩, ⟨(508836222937/10000000000000 : ℚ),(254418111469/5000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2929360033133/10000000000000 : ℚ),(1464680016567/5000000000000 : ℚ)⟩, ⟨(1720909209579/10000000000000 : ℚ),(86045460479/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-221691939165477/200000000000000 : ℚ), (-17/10 : ℚ), (-15757778001599/40000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (412527845877363/200000000000000 : ℚ), (27/10 : ℚ), (215065214302257/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4709618872043303/17722000000000000 : ℚ), (-62219760104097/470000000000000 : ℚ), (-9008298823639471/7425000000000000 : ℚ)]
            pairSlope := ![(150370131849327/173066406250000 : ℚ), (837816683757/1468750000000 : ℚ), (3971274766823/1812744140625 : ℚ)]
            pairLower := ![(2209/5408 : ℚ), (3/10 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(157/256 : ℚ), (119/240 : ℚ), (12509/13312 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1630087787981/2500000000000 : ℚ),(260814046077/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2317320294351/10000000000000 : ℚ),(144832518397/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1909851138321/2500000000000 : ℚ),(1527880910657/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(796537830749/2000000000000 : ℚ),(1991344576873/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(55719781701/625000000000 : ℚ),(891516507217/10000000000000 : ℚ)⟩, ⟨(24216278639/625000000000 : ℚ),(15498418329/400000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1335522347391/5000000000000 : ℚ),(2671044694783/10000000000000 : ℚ)⟩, ⟨(15045493699/100000000000 : ℚ),(1504549369901/10000000000000 : ℚ)⟩, ⟨(8453646156481/10000000000000 : ℚ),(4226823078241/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-90564833842249/80000000000000 : ℚ), (-7/4 : ℚ), (-31575816056089/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (166741138999501/80000000000000 : ℚ), (11/4 : ℚ), (85278504336663/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11721866209555859/44305000000000000 : ℚ), (-30589843491403/235000000000000 : ℚ), (-18432684870735763/14850000000000000 : ℚ)]
            pairSlope := ![(37054354956307/43266601562500 : ℚ), (1631800353069/2937500000000 : ℚ), (4020261849292/1812744140625 : ℚ)]
            pairLower := ![(2209/5408 : ℚ), (3/10 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(157/256 : ℚ), (119/240 : ℚ), (12509/13312 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(808614587877/1250000000000 : ℚ),(6468916703017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17620433067/78125000000 : ℚ),(2255415432577/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1515828536359/2000000000000 : ℚ),(1894785670449/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1938147825833/5000000000000 : ℚ),(3876295651667/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(852486167009/10000000000000 : ℚ),(85248616701/1000000000000 : ℚ)⟩, ⟨(364824041797/10000000000000 : ℚ),(182412020899/5000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2606538472633/10000000000000 : ℚ),(1303269236317/5000000000000 : ℚ)⟩, ⟨(1452690943843/10000000000000 : ℚ),(363172735961/2500000000000 : ℚ)⟩, ⟨(6583897487/7812500000 : ℚ),(8427388783361/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-297014887059723/200000000000000 : ℚ), (-17/10 : ℚ), (-93948101705341/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (495945621296397/200000000000000 : ℚ), (27/10 : ℚ), (48052763526717/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1217205859320443/3615000000000000 : ℚ), (-62219760104097/470000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
            pairSlope := ![(67900138433647/67781250000000 : ℚ), (837816683757/1468750000000 : ℚ), (2154241993759/859375000000 : ℚ)]
            pairLower := ![(4929/10816 : ℚ), (3/10 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(21/32 : ℚ), (119/240 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8735731972343/10000000000000 : ℚ),(1091966496543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17269871637/62500000000 : ℚ),(2763179461921/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1836835634431/2000000000000 : ℚ),(2296044543039/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4449329956177/10000000000000 : ℚ),(2224664978089/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(149754123579/1250000000000 : ℚ),(1198032988633/10000000000000 : ℚ)⟩, ⟨(24216278639/625000000000 : ℚ),(15498418329/400000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(15045493699/100000000000 : ℚ),(1504549369901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-121994509817891/80000000000000 : ℚ), (-7/4 : ℚ), (-37773989201659/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (201546811174599/80000000000000 : ℚ), (11/4 : ℚ), (95581318776779/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2433826444415759/7230000000000000 : ℚ), (-30589843491403/235000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
            pairSlope := ![(336007414302703/338906250000000 : ℚ), (1631800353069/2937500000000 : ℚ), (1094706239007/429687500000 : ℚ)]
            pairLower := ![(4929/10816 : ℚ), (3/10 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(21/32 : ℚ), (119/240 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(8713893558419/10000000000000 : ℚ),(435694677921/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2698142085831/10000000000000 : ℚ),(337267760729/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(4580609344877/5000000000000 : ℚ),(1832243737951/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135768918717/312500000000 : ℚ),(868921079789/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1151869778233/10000000000000 : ℚ),(575934889117/5000000000000 : ℚ)⟩, ⟨(364824041797/10000000000000 : ℚ),(182412020899/5000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1452690943843/10000000000000 : ℚ),(363172735961/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-77038389542523/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (212044191099453/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-123639957327623041/541850000000000000 : ℚ), (-18637202862797/125000000000000 : ℚ), (-27154646538471/19960937500000 : ℚ)]
          pairSlope := ![(3409139872639241/4233203125000000 : ℚ), (9522599349567/15625000000000 : ℚ), (47115584038471/19960937500000 : ℚ)]
          pairLower := ![(479/1312 : ℚ), (43/134 : ℚ), (2817/3328 : ℚ)]
          pairUpper := ![(103/169 : ℚ), (34/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2265834986543/10000000000000 : ℚ),(141614686659/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3926744279619/10000000000000 : ℚ),(196337213981/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(329195989697/5000000000000 : ℚ),(131678395879/2000000000000 : ℚ)⟩, ⟨(464709846349/10000000000000 : ℚ),(9294196927/200000000000 : ℚ)⟩, ⟨(1593931076183/2500000000000 : ℚ),(6375724304733/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(262643347031/1000000000000 : ℚ),(2626433470311/10000000000000 : ℚ)⟩, ⟨(1601736634357/10000000000000 : ℚ),(800868317179/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-30861433645039/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (84045619650641/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-61406024413041113/270925000000000000 : ℚ), (-36723407754677/250000000000000 : ℚ), (-27842613075703/19960937500000 : ℚ)]
          pairSlope := ![(6707832136015517/8466406250000000 : ℚ), (74322174223413/125000000000000 : ℚ), (47803550575703/19960937500000 : ℚ)]
          pairLower := ![(479/1312 : ℚ), (43/134 : ℚ), (2817/3328 : ℚ)]
          pairUpper := ![(103/169 : ℚ), (34/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2204388117501/10000000000000 : ℚ),(1102194058751/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(764051087733/2000000000000 : ℚ),(1910127719333/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(626043651011/10000000000000 : ℚ),(156510912753/2500000000000 : ℚ)⟩, ⟨(439035923607/10000000000000 : ℚ),(54879490451/1250000000000 : ℚ)⟩, ⟨(1580700950467/2500000000000 : ℚ),(6322803801869/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2562205329757/10000000000000 : ℚ),(1281102664879/5000000000000 : ℚ)⟩, ⟨(774161053023/5000000000000 : ℚ),(1548322106047/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-67110937057137/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (194402935060893/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2558503120442659/11614000000000000 : ℚ), (-188355270209403/1957000000000000 : ℚ), (-4153702687503/3125000000000 : ℚ)]
            pairSlope := ![(140257653425483/181468750000000 : ℚ), (34722499425449/76445312500000 : ℚ), (7278702687503/3125000000000 : ℚ)]
            pairLower := ![(1033/2720 : ℚ), (37/128 : ℚ), (173/208 : ℚ)]
            pairUpper := ![(101/176 : ℚ), (52/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(986925544957/5000000000000 : ℚ),(394770217983/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3600054352979/10000000000000 : ℚ),(180002717649/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(91547152447/1250000000000 : ℚ),(732377219577/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(3040349276441/5000000000000 : ℚ),(6080698552883/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1116229537197/5000000000000 : ℚ),(446491814879/2000000000000 : ℚ)⟩, ⟨(897302713801/10000000000000 : ℚ),(448651356901/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-26815919169407/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (76856748089341/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1586503642138387/7258750000000000 : ℚ), (-367961872403563/3914000000000000 : ℚ), (-29800800531641/21875000000000 : ℚ)]
            pairSlope := ![(68888555168037/90734375000000 : ℚ), (67147316170809/152890625000000 : ℚ), (51675800531641/21875000000000 : ℚ)]
            pairLower := ![(1033/2720 : ℚ), (37/128 : ℚ), (173/208 : ℚ)]
            pairUpper := ![(101/176 : ℚ), (52/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1915422797813/10000000000000 : ℚ),(957711398907/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(698697709903/2000000000000 : ℚ),(873372137379/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(697768561507/10000000000000 : ℚ),(174442140377/2500000000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(3012469210321/5000000000000 : ℚ),(6024938420643/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2171320543711/10000000000000 : ℚ),(67853766991/312500000000 : ℚ)⟩, ⟨(42906092697/500000000000 : ℚ),(858121853941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-85379960389203/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (9048957511689/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1190175330093793/3890000000000000 : ℚ), (-6103602735876857/37415000000000000 : ℚ), (-26707569679533/19531250000000 : ℚ)]
            pairSlope := ![(28546157560399/30390625000000 : ℚ), (91653269587557/146152343750000 : ℚ), (46238819679533/19531250000000 : ℚ)]
            pairLower := ![(971/2176 : ℚ), (187/512 : ℚ), (707/832 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (61/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2511175305563/10000000000000 : ℚ),(627793826391/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4189332181337/10000000000000 : ℚ),(2094666090669/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(226382530759/2000000000000 : ℚ),(282978163449/2500000000000 : ℚ)⟩, ⟨(329544029207/5000000000000 : ℚ),(131817611683/2000000000000 : ℚ)⟩, ⟨(3221583858479/5000000000000 : ℚ),(6443167716959/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(276153469301/2000000000000 : ℚ),(690383673253/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-34268230489581/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (89836762045437/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1187649865231137/3890000000000000 : ℚ), (-2407526840531917/14966000000000000 : ℚ), (-3423328197949/2441406250000 : ℚ)]
            pairSlope := ![(28197111077787/30390625000000 : ℚ), (89451141458167/146152343750000 : ℚ), (5864734447949/2441406250000 : ℚ)]
            pairLower := ![(971/2176 : ℚ), (187/512 : ℚ), (707/832 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (61/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1223865374627/5000000000000 : ℚ),(489546149851/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4083489183883/10000000000000 : ℚ),(1020872295971/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(217430731819/2000000000000 : ℚ),(135894207387/1250000000000 : ℚ)⟩, ⟨(626717793667/10000000000000 : ℚ),(156679448417/2500000000000 : ℚ)⟩, ⟨(1278186529483/2000000000000 : ℚ),(798866580927/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(332764372547/2500000000000 : ℚ),(1331057490189/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 3 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (9/16 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (9/16 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-90872145823479/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (235280359838853/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-41647784713879/132500000000000 : ℚ), (-86697016384987/302500000000000 : ℚ), (-4998928500756149/5121875000000000 : ℚ)]
          pairSlope := ![(45443843688627/47617187500000 : ℚ), (211325888589/236328125000 : ℚ), (153871270777679/80029296875000 : ℚ)]
          pairLower := ![(391/864 : ℚ), (9/20 : ℚ), (327/448 : ℚ)]
          pairUpper := ![(161/256 : ℚ), (303/512 : ℚ), (6029/6656 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2672710171277/10000000000000 : ℚ),(1336355085639/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4357043700719/10000000000000 : ℚ),(54463046259/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1175682734139/10000000000000 : ℚ),(58784136707/500000000000 : ℚ)⟩, ⟨(1157907287347/10000000000000 : ℚ),(289476821837/2500000000000 : ℚ)⟩, ⟨(854787750803/2000000000000 : ℚ),(133560586063/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(2425862618881/10000000000000 : ℚ),(1212931309441/5000000000000 : ℚ)⟩, ⟨(7655724924953/10000000000000 : ℚ),(3827862462477/5000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-36514713682073/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (93541126176421/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-166315799520591/530000000000000 : ℚ), (-17277911393581/60500000000000 : ℚ), (-1018940327378131/1024375000000000 : ℚ)]
          pairSlope := ![(44908363255563/47617187500000 : ℚ), (156309045803/177246093750 : ℚ), (12415165846993/6402343750000 : ℚ)]
          pairLower := ![(391/864 : ℚ), (9/20 : ℚ), (327/448 : ℚ)]
          pairUpper := ![(161/256 : ℚ), (303/512 : ℚ), (6029/6656 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40753028663/156250000000 : ℚ),(2608193834433/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(850373874331/2000000000000 : ℚ),(531483671457/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(56499329689/500000000000 : ℚ),(1129986593781/10000000000000 : ℚ)⟩, ⟨(44503524243/400000000000 : ℚ),(278147026519/2500000000000 : ℚ)⟩, ⟨(841437333083/2000000000000 : ℚ),(525898333177/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(2363060472499/10000000000000 : ℚ),(945224189/4000000000 : ℚ)⟩, ⟨(761794651349/1000000000000 : ℚ),(7617946513491/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-115311424887317/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (10933911016533/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-150393007238699/346250000000000 : ℚ), (-4049559390457/10000000000000 : ℚ), (-1909813221743613/1793000000000000 : ℚ)]
          pairSlope := ![(50235110605701/43281250000000 : ℚ), (1451294442881/1312500000000 : ℚ), (141888200880881/70039062500000 : ℚ)]
          pairLower := ![(911/1728 : ℚ), (21/40 : ℚ), (687/896 : ℚ)]
          pairUpper := ![(11/16 : ℚ), (21/32 : ℚ), (383/416 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(847878124171/2500000000000 : ℚ),(678302499337/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5061995840987/10000000000000 : ℚ),(1265498960247/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(443886087653/2500000000000 : ℚ),(1775544350613/10000000000000 : ℚ)⟩, ⟨(877809190533/5000000000000 : ℚ),(1755618381067/10000000000000 : ℚ)⟩, ⟨(4881480558383/10000000000000 : ℚ),(305092534899/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(1599980511153/2000000000000 : ℚ),(3999951277883/5000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-46539856430183/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (109156109094549/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1208111959378643/2770000000000000 : ℚ), (-507566177543/1250000000000 : ℚ), (-19494099990973423/17930000000000000 : ℚ)]
          pairSlope := ![(9984631135671/8656250000000 : ℚ), (1440121750133/1312500000000 : ℚ), (143317242139981/70039062500000 : ℚ)]
          pairLower := ![(911/1728 : ℚ), (21/40 : ℚ), (687/896 : ℚ)]
          pairUpper := ![(11/16 : ℚ), (21/32 : ℚ), (383/416 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3324275459297/10000000000000 : ℚ),(1662137729649/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4961641322479/10000000000000 : ℚ),(62020516531/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(343922233447/2000000000000 : ℚ),(429902791809/2500000000000 : ℚ)⟩, ⟨(1699957580187/10000000000000 : ℚ),(424989395047/2500000000000 : ℚ)⟩, ⟨(2408540784141/5000000000000 : ℚ),(4817081568283/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(995863883233/1250000000000 : ℚ),(1593382213173/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-118210012377307/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (277654145911983/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2889743554383283/6710000000000000 : ℚ), (-11315616526012619/36245000000000000 : ℚ), (-12258087193509/8593750000000 : ℚ)]
            pairSlope := ![(60594460308711/52421875000000 : ℚ), (16590887448969/17697753906250 : ℚ), (20851837193509/8593750000000 : ℚ)]
            pairLower := ![(301/576 : ℚ), (61/127 : ℚ), (393/448 : ℚ)]
            pairUpper := ![(463/672 : ℚ), (303/512 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3476765069919/10000000000000 : ℚ),(21729781687/62500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2570871721407/5000000000000 : ℚ),(1028348688563/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(433439854131/2500000000000 : ℚ),(69350376661/400000000000 : ℚ)⟩, ⟨(276153469301/2000000000000 : ℚ),(690383673253/5000000000000 : ℚ)⟩, ⟨(1755291528803/2500000000000 : ℚ),(7021166115213/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1828696538559/5000000000000 : ℚ),(3657393077119/10000000000000 : ℚ)⟩, ⟨(2425862618881/10000000000000 : ℚ),(1212931309441/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-47731669910243/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (22185352140677/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2901315853556699/6710000000000000 : ℚ), (-22582681397157091/72490000000000000 : ℚ), (-12578915680229/8593750000000 : ℚ)]
            pairSlope := ![(30106074263139/26210937500000 : ℚ), (131064378753497/141582031250000 : ℚ), (21172665680229/8593750000000 : ℚ)]
            pairLower := ![(301/576 : ℚ), (61/127 : ℚ), (393/448 : ℚ)]
            pairUpper := ![(463/672 : ℚ), (303/512 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3409404993587/10000000000000 : ℚ),(852351248397/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5042125486517/10000000000000 : ℚ),(2521062743259/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(839201087167/5000000000000 : ℚ),(335680434867/2000000000000 : ℚ)⟩, ⟨(332764372547/2500000000000 : ℚ),(1331057490189/10000000000000 : ℚ)⟩, ⟨(1743833368563/2500000000000 : ℚ),(6975333474253/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1794949476473/5000000000000 : ℚ),(3589898952947/10000000000000 : ℚ)⟩, ⟨(2363060472499/10000000000000 : ℚ),(945224189/4000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-141931662021691/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (62307813000411/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6704535385312631/12130000000000000 : ℚ), (-263396378768397/610000000000000 : ℚ), (-10856256312399/7421875000000 : ℚ)]
            pairSlope := ![(127516556292741/94765625000000 : ℚ), (6120240813723/5337500000000 : ℚ), (18278131312399/7421875000000 : ℚ)]
            pairLower := ![(677/1152 : ℚ), (70/127 : ℚ), (801/896 : ℚ)]
            pairUpper := ![(31/42 : ℚ), (21/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(834892129539/2000000000000 : ℚ),(260903790481/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2884620972241/5000000000000 : ℚ),(5769241944483/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2380497402433/10000000000000 : ℚ),(1190248701217/5000000000000 : ℚ)⟩, ⟨(1001070505111/5000000000000 : ℚ),(2002141010223/10000000000000 : ℚ)⟩, ⟨(3694419191971/5000000000000 : ℚ),(7388838383943/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(220228486227/500000000000 : ℚ),(4404569724541/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-57504586907457/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (124886505643273/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-211300615367183/379062500000000 : ℚ), (-264394795225359/610000000000000 : ℚ), (-11145293648133/7421875000000 : ℚ)]
            pairSlope := ![(127268581116663/94765625000000 : ℚ), (7598993906249/6671875000000 : ℚ), (18567168648133/7421875000000 : ℚ)]
            pairLower := ![(677/1152 : ℚ), (70/127 : ℚ), (801/896 : ℚ)]
            pairUpper := ![(31/42 : ℚ), (21/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1026867623347/2500000000000 : ℚ),(4107470493389/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5676659347421/10000000000000 : ℚ),(2838329673711/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(231805919119/1000000000000 : ℚ),(2318059191191/10000000000000 : ℚ)⟩, ⟨(97169368829/500000000000 : ℚ),(1943387376581/10000000000000 : ℚ)⟩, ⟨(367377366799/500000000000 : ℚ),(7347547335981/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4338195399391/10000000000000 : ℚ),(135568606231/312500000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-116797938376399/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (275561202751533/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8300866390250337/18160000000000000 : ℚ), (-36912912030493/137500000000000 : ℚ), (-6616908944277/4726562500000 : ℚ)]
            pairSlope := ![(340379878268677/283750000000000 : ℚ), (733807461549/859375000000 : ℚ), (11343471444277/4726562500000 : ℚ)]
            pairLower := ![(5789/10816 : ℚ), (9/20 : ℚ), (775/896 : ℚ)]
            pairUpper := ![(45/64 : ℚ), (271/480 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3435233481657/10000000000000 : ℚ),(1717616740829/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5102985236139/10000000000000 : ℚ),(255149261807/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(924739813337/5000000000000 : ℚ),(73979185067/400000000000 : ℚ)⟩, ⟨(1157907287347/10000000000000 : ℚ),(289476821837/2500000000000 : ℚ)⟩, ⟨(6759008158777/10000000000000 : ℚ),(3379504079389/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩, ⟨(2136317236079/10000000000000 : ℚ),(26703965451/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-47150998391193/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (110066102987731/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4171606319759391/9080000000000000 : ℚ), (-7346511412987/27500000000000 : ℚ), (-13575778845913/9453125000000 : ℚ)]
            pairSlope := ![(169299549402399/141875000000000 : ℚ), (144529565343/171875000000 : ℚ), (23028903845913/9453125000000 : ℚ)]
            pairLower := ![(5789/10816 : ℚ), (9/20 : ℚ), (775/896 : ℚ)]
            pairUpper := ![(45/64 : ℚ), (271/480 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52623882133/156250000000 : ℚ),(3367928456513/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(250150234063/500000000000 : ℚ),(5003004681261/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(44814277991/250000000000 : ℚ),(1792571119641/10000000000000 : ℚ)⟩, ⟨(44503524243/400000000000 : ℚ),(278147026519/2500000000000 : ℚ)⟩, ⟨(41938478709/62500000000 : ℚ),(6710156593441/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(415223708339/2000000000000 : ℚ),(16219676107/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-28115617564769/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (309665062689867/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-948062954990631/1637500000000000 : ℚ), (-50120253976889/130000000000000 : ℚ), (-11753680123569/8164062500000 : ℚ)]
            pairSlope := ![(17720340373281/12792968750000 : ℚ), (86837253489/81250000000 : ℚ), (19917742623569/8164062500000 : ℚ)]
            pairLower := ![(12949/21632 : ℚ), (21/40 : ℚ), (1583/1792 : ℚ)]
            pairUpper := ![(3/4 : ℚ), (19/30 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1033662410469/2500000000000 : ℚ),(4134649641877/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143363454949/250000000000 : ℚ),(5734538197961/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(500387899003/2000000000000 : ℚ),(312742436877/1250000000000 : ℚ)⟩, ⟨(877809190533/5000000000000 : ℚ),(1755618381067/10000000000000 : ℚ)⟩, ⟨(894326024579/1250000000000 : ℚ),(7154608196633/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1456724213793/5000000000000 : ℚ),(2913448427587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-56946070771601/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (124113248826831/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19139016309990813/32750000000000000 : ℚ), (-50206141493291/130000000000000 : ℚ), (-3015813934747/2041015625000 : ℚ)]
            pairSlope := ![(354017823251053/255859375000000 : ℚ), (688624667007/650000000000 : ℚ), (5056829559747/2041015625000 : ℚ)]
            pairLower := ![(12949/21632 : ℚ), (21/40 : ℚ), (1583/1792 : ℚ)]
            pairUpper := ![(3/4 : ℚ), (19/30 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1016894120921/2500000000000 : ℚ),(813515296737/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(564151131031/1000000000000 : ℚ),(5641511310311/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2438561880643/10000000000000 : ℚ),(609640470161/2500000000000 : ℚ)⟩, ⟨(1699957580187/10000000000000 : ℚ),(424989395047/2500000000000 : ℚ)⟩, ⟨(1422076621743/2000000000000 : ℚ),(1777595777179/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(711916339633/2500000000000 : ℚ),(2847665358533/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-84149036714713/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (224164899073827/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1416477756922007/4918500000000000 : ℚ), (-766164406587637/2856250000000000 : ℚ), (-11289420967203821/11425000000000000 : ℚ)]
          pairSlope := ![(43379093107273/48032226562500 : ℚ), (38234128590091/44628906250000 : ℚ), (21607479752469/11157226562500 : ℚ)]
          pairLower := ![(575/1312 : ℚ), (113/256 : ℚ), (153/208 : ℚ)]
          pairUpper := ![(857/1408 : ℚ), (77/134 : ℚ), (929/1024 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1237485834039/5000000000000 : ℚ),(2474971668079/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41512018347/100000000000 : ℚ),(4151201834701/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1078156550979/10000000000000 : ℚ),(53907827549/500000000000 : ℚ)⟩, ⟨(1099167531141/10000000000000 : ℚ),(549583765571/5000000000000 : ℚ)⟩, ⟨(4364111709309/10000000000000 : ℚ),(436411170931/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2617104421747/10000000000000 : ℚ),(654276105437/2500000000000 : ℚ)⟩, ⟨(2240484802487/10000000000000 : ℚ),(280060600311/1250000000000 : ℚ)⟩, ⟨(1537667872707/2000000000000 : ℚ),(480521210221/625000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-33765103597481/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (88995152083981/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-28236875792477167/98370000000000000 : ℚ), (-6099905448508337/22850000000000000 : ℚ), (-23016347267906889/22850000000000000 : ℚ)]
          pairSlope := ![(684773862131359/768515625000000 : ℚ), (37658746153437/44628906250000 : ℚ), (43594066234251/22314453125000 : ℚ)]
          pairLower := ![(575/1312 : ℚ), (113/256 : ℚ), (153/208 : ℚ)]
          pairUpper := ![(857/1408 : ℚ), (77/134 : ℚ), (929/1024 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(301474139263/1250000000000 : ℚ),(482358622821/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(809046837127/2000000000000 : ℚ),(1011308546409/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(129323824501/1250000000000 : ℚ),(1034590596009/10000000000000 : ℚ)⟩, ⟨(263782405051/2500000000000 : ℚ),(211025924041/2000000000000 : ℚ)⟩, ⟨(2148806296633/5000000000000 : ℚ),(4297612593267/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2552936188317/10000000000000 : ℚ),(1276468094159/5000000000000 : ℚ)⟩, ⟨(1089635648213/5000000000000 : ℚ),(2179271296427/10000000000000 : ℚ)⟩, ⟨(7651002303593/10000000000000 : ℚ),(3825501151797/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-108608427585677/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (263232570530781/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6087404501529499/14970000000000000 : ℚ), (-16420615545997903/42610000000000000 : ℚ), (-672547956538239/625000000000000 : ℚ)]
          pairSlope := ![(65102195663087/58476562500000 : ℚ), (89129018763313/83222656250000 : ℚ), (4975873742099/2441406250000 : ℚ)]
          pairLower := ![(1351/2624 : ℚ), (265/512 : ℚ), (321/416 : ℚ)]
          pairUpper := ![(59/88 : ℚ), (43/67 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(399295689653/1250000000000 : ℚ),(127774620689/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4874677232051/10000000000000 : ℚ),(1218669308013/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(104099134041/625000000000 : ℚ),(1665586144657/10000000000000 : ℚ)⟩, ⟨(1689409628321/10000000000000 : ℚ),(844704814161/5000000000000 : ℚ)⟩, ⟨(4966055796569/10000000000000 : ℚ),(496605579657/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(33977953419/100000000000 : ℚ),(3397795341901/10000000000000 : ℚ)⟩, ⟨(150984674523/500000000000 : ℚ),(3019693490461/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-43785930354303/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (21000057247631/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3663034069830523/8982000000000000 : ℚ), (-328993178465407/852200000000000 : ℚ), (-1373229447235953/1250000000000000 : ℚ)]
          pairSlope := ![(48463886450221/43857421875000 : ℚ), (22089666628347/20805664062500 : ℚ), (40214790595317/19531250000000 : ℚ)]
          pairLower := ![(1351/2624 : ℚ), (265/512 : ℚ), (321/416 : ℚ)]
          pairUpper := ![(59/88 : ℚ), (43/67 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3127566453877/10000000000000 : ℚ),(1563783226939/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(149148133861/312500000000 : ℚ),(4772740283553/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(161120824409/1000000000000 : ℚ),(1611208244091/10000000000000 : ℚ)⟩, ⟨(1634683807269/10000000000000 : ℚ),(163468380727/1000000000000 : ℚ)⟩, ⟨(1225525038173/2500000000000 : ℚ),(4902100152693/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1665273948213/5000000000000 : ℚ),(3330547896427/10000000000000 : ℚ)⟩, ⟨(2953469874633/10000000000000 : ℚ),(1476734937317/5000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-107655121222649/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (261775428311223/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-138376871695090051/358265000000000000 : ℚ), (-20906972144089/72500000000000 : ℚ), (-204028035823/142578125000 : ℚ)]
            pairSlope := ![(3022033862312881/2798945312500000 : ℚ), (32325748395617/36250000000000 : ℚ), (346606160823/142578125000 : ℚ)]
            pairLower := ![(1315/2624 : ℚ), (125/268 : ℚ), (5853/6656 : ℚ)]
            pairUpper := ![(112/169 : ℚ), (77/134 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1583163547391/5000000000000 : ℚ),(3166327094783/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2423846558437/5000000000000 : ℚ),(7756308987/16000000000 : ℚ)⟩]
            lowerPowers := ![⟨(309690002377/2000000000000 : ℚ),(774225005943/5000000000000 : ℚ)⟩, ⟨(255107417837/2000000000000 : ℚ),(637768544593/5000000000000 : ℚ)⟩, ⟨(7067178639189/10000000000000 : ℚ),(706717863919/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3293021443441/10000000000000 : ℚ),(1646510721721/5000000000000 : ℚ)⟩, ⟨(2240484802487/10000000000000 : ℚ),(280060600311/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-43394515703221/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (20880400690149/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-277305070522015319/716530000000000000 : ℚ), (-83325873388701/290000000000000 : ℚ), (-11515885760213/7841796875000 : ℚ)]
            pairSlope := ![(5993934940532253/5597890625000000 : ℚ), (31873888461041/36250000000000 : ℚ), (19357682635213/7841796875000 : ℚ)]
            pairLower := ![(1315/2624 : ℚ), (125/268 : ℚ), (5853/6656 : ℚ)]
            pairUpper := ![(112/169 : ℚ), (77/134 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1549804132257/5000000000000 : ℚ),(619921652903/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4745545611397/10000000000000 : ℚ),(2372772805699/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(747937468653/5000000000000 : ℚ),(1495874937307/10000000000000 : ℚ)⟩, ⟨(61390596969/500000000000 : ℚ),(1227811939381/10000000000000 : ℚ)⟩, ⟨(7021894979197/10000000000000 : ℚ),(3510947489599/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(161298797241/500000000000 : ℚ),(3225975944821/10000000000000 : ℚ)⟩, ⟨(1089635648213/5000000000000 : ℚ),(2179271296427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-131761724247057/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (297290998371447/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-82693903256332541/162756250000000000 : ℚ), (-223701895675941/550000000000000 : ℚ), (-19866879845661/13544921875000 : ℚ)]
            pairSlope := ![(12982915735102729/10172265625000000 : ℚ), (18979358664707/17187500000000 : ℚ), (33411801720661/13544921875000 : ℚ)]
            pairLower := ![(2987/5248 : ℚ), (289/536 : ℚ), (11925/13312 : ℚ)]
            pairUpper := ![(121/169 : ℚ), (43/67 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1937672415397/5000000000000 : ℚ),(775068966159/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(550538885873/1000000000000 : ℚ),(5505388858731/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1091746414207/5000000000000 : ℚ),(436698565683/2000000000000 : ℚ)⟩, ⟨(235824681347/1250000000000 : ℚ),(1886597450777/10000000000000 : ℚ)⟩, ⟨(3714930703051/5000000000000 : ℚ),(7429861406103/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(811439963723/2000000000000 : ℚ),(507149977327/1250000000000 : ℚ)⟩, ⟨(150984674523/500000000000 : ℚ),(3019693490461/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-10662142960663/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (4760436642533/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-133229390558731383/260410000000000000 : ℚ), (-112150589644937/275000000000000 : ℚ), (-2549599408194/1693115234375 : ℚ)]
            pairSlope := ![(1293756793555291/1017226562500000 : ℚ), (75324754361767/68750000000000 : ℚ), (4242714642569/1693115234375 : ℚ)]
            pairLower := ![(2987/5248 : ℚ), (289/536 : ℚ), (11925/13312 : ℚ)]
            pairUpper := ![(121/169 : ℚ), (43/67 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(761581640047/2000000000000 : ℚ),(951977050059/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5409587093787/10000000000000 : ℚ),(1352396773447/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(42456465401/200000000000 : ℚ),(2122823270051/10000000000000 : ℚ)⟩, ⟨(457304952383/2500000000000 : ℚ),(1829219809533/10000000000000 : ℚ)⟩, ⟨(1477819736299/2000000000000 : ℚ),(923637335187/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(49874820273/125000000000 : ℚ),(3989985621841/10000000000000 : ℚ)⟩, ⟨(2953469874633/10000000000000 : ℚ),(1476734937317/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-106500862821343/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (260004715726401/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10005255008876353/24452500000000000 : ℚ), (-9035643479645633/35690000000000000 : ℚ), (-24166160927501/17187500000000 : ℚ)]
            pairSlope := ![(3421128489559/3056562500000 : ℚ), (114677631843287/139414062500000 : ℚ), (41353660927501/17187500000000 : ℚ)]
            pairLower := ![(2789/5440 : ℚ), (113/256 : ℚ), (361/416 : ℚ)]
            pairUpper := ![(119/176 : ℚ), (70/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3132378318273/10000000000000 : ℚ),(1566189159137/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4814902143081/10000000000000 : ℚ),(2407451071541/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1646622173447/10000000000000 : ℚ),(205827771681/1250000000000 : ℚ)⟩, ⟨(1099167531141/10000000000000 : ℚ),(549583765571/5000000000000 : ℚ)⟩, ⟨(3409474579711/5000000000000 : ℚ),(6818949159423/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3476102649147/10000000000000 : ℚ),(869025662287/2500000000000 : ℚ)⟩, ⟨(1001070505111/5000000000000 : ℚ),(2002141010223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-8584135765469/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (103675104809507/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-627238276767487/1528281250000000 : ℚ), (-8981629447240331/35690000000000000 : ℚ), (-12396236411043/8593750000000 : ℚ)]
            pairSlope := ![(67926542494811/61131250000000 : ℚ), (14101091882469/17426757812500 : ℚ), (20989986411043/8593750000000 : ℚ)]
            pairLower := ![(2789/5440 : ℚ), (113/256 : ℚ), (361/416 : ℚ)]
            pairUpper := ![(119/176 : ℚ), (70/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(153288138669/500000000000 : ℚ),(3065762773381/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1178126191017/2500000000000 : ℚ),(4712504764069/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(796262832403/5000000000000 : ℚ),(1592525664807/10000000000000 : ℚ)⟩, ⟨(263782405051/2500000000000 : ℚ),(211025924041/2000000000000 : ℚ)⟩, ⟨(6770771321377/10000000000000 : ℚ),(3385385660689/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3408743378571/10000000000000 : ℚ),(852185844643/2500000000000 : ℚ)⟩, ⟨(97169368829/500000000000 : ℚ),(1943387376581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-26128381827829/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (295697654150661/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-94178017536616393/177290000000000000 : ℚ), (-25072312096829419/67930000000000000 : ℚ), (-5362282603103/3710937500000 : ℚ)]
            pairSlope := ![(363544731228657/277015625000000 : ℚ), (137918761139701/132675781250000 : ℚ), (9073220103103/3710937500000 : ℚ)]
            pairLower := ![(6301/10880 : ℚ), (265/512 : ℚ), (737/832 : ℚ)]
            pairUpper := ![(8/11 : ℚ), (79/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1921204546163/5000000000000 : ℚ),(3842409092327/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5475882484271/10000000000000 : ℚ),(342242655267/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2288271636531/10000000000000 : ℚ),(572067909133/2500000000000 : ℚ)⟩, ⟨(1689409628321/10000000000000 : ℚ),(844704814161/5000000000000 : ℚ)⟩, ⟨(288329598731/400000000000 : ℚ),(1802059992069/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2116180554171/5000000000000 : ℚ),(4232361108343/10000000000000 : ℚ)⟩, ⟨(693846031371/2500000000000 : ℚ),(555076825097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-52849284389983/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (118354363524837/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-94910035450846759/177290000000000000 : ℚ), (-2509480546956189/6793000000000000 : ℚ), (-11007742930529/7421875000000 : ℚ)]
            pairSlope := ![(362570871054117/277015625000000 : ℚ), (683004010799/663378906250 : ℚ), (18429617930529/7421875000000 : ℚ)]
            pairLower := ![(6301/10880 : ℚ), (265/512 : ℚ), (737/832 : ℚ)]
            pairUpper := ![(8/11 : ℚ), (79/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3774948884997/10000000000000 : ℚ),(1887474442499/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5379743796583/10000000000000 : ℚ),(672467974573/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2226622568697/10000000000000 : ℚ),(1113311284349/5000000000000 : ℚ)⟩, ⟨(1634683807269/10000000000000 : ℚ),(163468380727/1000000000000 : ℚ)⟩, ⟨(7164674164533/10000000000000 : ℚ),(3582337082267/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(520688029011/1250000000000 : ℚ),(4165504232089/10000000000000 : ℚ)⟩, ⟨(2710280674669/10000000000000 : ℚ),(271028067467/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1/2,1/8,0] : Fin 4 → ℝ) i) ((![5/8,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/2,1/2,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![5/8,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,1/2,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![5/8,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart037
end

section
namespace HlawkaHalfFarEta12CoverPart042
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 0 (15/16 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-1/16 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 0 (29/32 : ℚ)
    (.split 1 (1/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-1897308112241/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (20588441224941/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(83668238051/30000000000000 : ℚ), (17067481909133/29007500000000000 : ℚ), (-882119032693963/930000000000000 : ℚ)]
          pairSlope := ![(-191029783/7324218750 : ℚ), (91347518705993/1812968750000000 : ℚ), (3433147492097/1816406250000 : ℚ)]
          pairLower := ![(-13/82 : ℚ), (-2/173 : ℚ), (23/32 : ℚ)]
          pairUpper := ![(193/2624 : ℚ), (63/352 : ℚ), (461/512 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5580317977/1000000000000 : ℚ),(55803179771/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(381267430091/10000000000000 : ℚ),(95316857523/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432742617/62500000000 : ℚ),(69238818721/10000000000000 : ℚ)⟩, ⟨(58892027/10000000000000 : ℚ),(14723007/2500000000000 : ℚ)⟩, ⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(272052307/312500000000 : ℚ),(348226953/400000000000 : ℚ)⟩, ⟨(96062590089/10000000000000 : ℚ),(9606259009/1000000000000 : ℚ)⟩, ⟨(7532924313577/10000000000000 : ℚ),(3766462156789/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-141934652851/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (7619453971987/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(15365989743259/6090000000000000 : ℚ), (31283570952661/58015000000000000 : ℚ), (-18720109030887/19375000000000 : ℚ)]
          pairSlope := ![(-22757793617/951562500000 : ℚ), (167648915406313/3625937500000000 : ℚ), (1153623601103/605468750000 : ℚ)]
          pairLower := ![(-13/82 : ℚ), (-2/173 : ℚ), (23/32 : ℚ)]
          pairUpper := ![(193/2624 : ℚ), (63/352 : ℚ), (461/512 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10138189489/2000000000000 : ℚ),(25345473723/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86584704227/2500000000000 : ℚ),(346338816909/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1262949893/200000000000 : ℚ),(63147494651/10000000000000 : ℚ)⟩, ⟨(9424009/2000000000000 : ℚ),(23560023/5000000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(152813619/200000000000 : ℚ),(7640680951/10000000000000 : ℚ)⟩, ⟨(22036072629/2500000000000 : ℚ),(88144290517/10000000000000 : ℚ)⟩, ⟨(374675380023/500000000000 : ℚ),(7493507600461/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-1326867319661/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (16437488376627/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(130016048401077/59742500000000000 : ℚ), (1429942562887/1230000000000000 : ℚ), (-22459387978649/28300000000000 : ℚ)]
            pairSlope := ![(-18423197931663/746781250000000 : ℚ), (5694165759833/153750000000000 : ℚ), (581490807994/345458984375 : ℚ)]
            pairLower := ![(-199/1336 : ℚ), (-1/34 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(43/672 : ℚ), (55/344 : ℚ), (1691/2048 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195127547/50000000000 : ℚ),(39025509401/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3043979329/100000000000 : ℚ),(304397932901/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(58509430283/10000000000000 : ℚ),(14627357571/2500000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5976787193/10000000000000 : ℚ),(2988393597/5000000000000 : ℚ)⟩, ⟨(70838844203/10000000000000 : ℚ),(17709711051/2500000000000 : ℚ)⟩, ⟨(5962067234651/10000000000000 : ℚ),(1490516808663/2500000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-493028426867/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (6043099205363/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(234538562276923/119485000000000000 : ℚ), (2922876100571/2767500000000000 : ℚ), (-2280046671002881/2830000000000000 : ℚ)]
            pairSlope := ![(-84144650713137/3733906250000000 : ℚ), (233992083179/6918750000000 : ℚ), (1168311528079/690917968750 : ℚ)]
            pairLower := ![(-199/1336 : ℚ), (-1/34 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(43/672 : ℚ), (55/344 : ℚ), (1691/2048 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35216316203/10000000000000 : ℚ),(8804079051/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68671581879/2500000000000 : ℚ),(274686327517/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(53195904813/10000000000000 : ℚ),(26597952407/5000000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5209220631/10000000000000 : ℚ),(651152579/1250000000000 : ℚ)⟩, ⟨(64634096011/10000000000000 : ℚ),(16158524003/2500000000000 : ℚ)⟩, ⟨(2952619994629/5000000000000 : ℚ),(5905239989259/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-2003457454493/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (21306363627141/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(186302693050161/79670000000000000 : ℚ), (1429942562887/1230000000000000 : ℚ), (-27636182534503/27500000000000 : ℚ)]
            pairSlope := ![(-1514697847831/155605468750000 : ℚ), (5694165759833/153750000000000 : ℚ), (209222249817/107421875000 : ℚ)]
            pairLower := ![(-661/5344 : ℚ), (-1/34 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(5/56 : ℚ), (55/344 : ℚ), (905/1024 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3682826203/625000000000 : ℚ),(58925219249/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(394562289391/10000000000000 : ℚ),(24660143087/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17712282543/5000000000000 : ℚ),(35424565087/10000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(7346514551/5000000000000 : ℚ),(14693029103/10000000000000 : ℚ)⟩, ⟨(70838844203/10000000000000 : ℚ),(17709711051/2500000000000 : ℚ)⟩, ⟨(3581882088471/5000000000000 : ℚ),(7163764176943/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-150026687389/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (7893098768599/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(83413528395829/39835000000000000 : ℚ), (2922876100571/2767500000000000 : ℚ), (-1239775959406309/1210000000000000 : ℚ)]
            pairSlope := ![(-5520138136961/622421875000000 : ℚ), (233992083179/6918750000000 : ℚ), (2321827341077/1181640625000 : ℚ)]
            pairLower := ![(-661/5344 : ℚ), (-1/34 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(5/56 : ℚ), (55/344 : ℚ), (905/1024 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2679047989/500000000000 : ℚ),(53580959781/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(179388608377/5000000000000 : ℚ),(71755443351/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(31909593929/10000000000000 : ℚ),(3190959393/1000000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(64634096011/10000000000000 : ℚ),(16158524003/2500000000000 : ℚ)⟩, ⟨(1423930221931/2000000000000 : ℚ),(889956388707/1250000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (1/4 : ℚ)
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-993980233221/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (13704038789319/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(268672585573857/153805000000000000 : ℚ), (49286739126247/38650000000000000 : ℚ), (-2486327716259359/2930000000000000 : ℚ)]
            pairSlope := ![(-40649273830277/1201601562500000 : ℚ), (5090279289073/150976562500000 : ℚ), (8029520938901/4578125000000 : ℚ)]
            pairLower := ![(-9/56 : ℚ), (-1/29 : ℚ), (159/224 : ℚ)]
            pairUpper := ![(959/21376 : ℚ), (109/704 : ℚ), (269/320 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1461735637/500000000000 : ℚ),(29234712741/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(126889248049/5000000000000 : ℚ),(253778496099/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(71836820561/10000000000000 : ℚ),(35918410281/5000000000000 : ℚ)⟩, ⟨(562983167/5000000000000 : ℚ),(225193267/2000000000000 : ℚ)⟩, ⟨(3870816909/9765625000 : ℚ),(3963716514817/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(458288379/2000000000000 : ℚ),(286430237/1250000000000 : ℚ)⟩, ⟨(32476959901/5000000000000 : ℚ),(64953919803/10000000000000 : ℚ)⟩, ⟨(3128932677251/5000000000000 : ℚ),(6257865354503/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-367366090977/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (5011291903937/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(487297967471517/307610000000000000 : ℚ), (1786520473087/1546000000000000 : ℚ), (-2527146679800543/2930000000000000 : ℚ)]
            pairSlope := ![(-9293494850087/300400390625000 : ℚ), (3714310226913/120781250000000 : ℚ), (16151873509289/9156250000000 : ℚ)]
            pairLower := ![(-9/56 : ℚ), (-1/29 : ℚ), (159/224 : ℚ)]
            pairUpper := ![(959/21376 : ℚ), (109/704 : ℚ), (269/320 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6560108767/2500000000000 : ℚ),(26240435069/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(227785995633/10000000000000 : ℚ),(113892997817/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16390410677/2500000000000 : ℚ),(65561642709/10000000000000 : ℚ)⟩, ⟨(475746399/5000000000000 : ℚ),(951492799/10000000000000 : ℚ)⟩, ⟨(1948184329879/5000000000000 : ℚ),(3896368659759/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(490505031/2500000000000 : ℚ),(15696161/80000000000 : ℚ)⟩, ⟨(59169521433/10000000000000 : ℚ),(29584760717/5000000000000 : ℚ)⟩, ⟨(1240755832217/2000000000000 : ℚ),(3101889580543/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-59136223967/8000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (17595706429899/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(76575769753071/38292500000000000 : ℚ), (49286739126247/38650000000000000 : ℚ), (-5240831793028321/4990000000000000 : ℚ)]
            pairSlope := ![(-48380879268127/2393281250000000 : ℚ), (5090279289073/150976562500000 : ℚ), (15603806006439/7796875000000 : ℚ)]
            pairLower := ![(-31/224 : ℚ), (-1/29 : ℚ), (701/896 : ℚ)]
            pairUpper := ![(709/10688 : ℚ), (109/704 : ℚ), (143/160 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43482517621/10000000000000 : ℚ),(21741258811/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40730801921/1250000000000 : ℚ),(325846415369/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(47974109697/10000000000000 : ℚ),(23987054849/5000000000000 : ℚ)⟩, ⟨(562983167/5000000000000 : ℚ),(225193267/2000000000000 : ℚ)⟩, ⟨(1030948611587/2000000000000 : ℚ),(322171441121/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(3293778857/5000000000000 : ℚ),(1317511543/2000000000000 : ℚ)⟩, ⟨(32476959901/5000000000000 : ℚ),(64953919803/10000000000000 : ℚ)⟩, ⟨(461491137607/625000000000 : ℚ),(7383858201713/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-550437234253/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (1296375189857/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(68808442095813/38292500000000000 : ℚ), (1786520473087/1546000000000000 : ℚ), (-5347616483526279/4990000000000000 : ℚ)]
            pairSlope := ![(-44077587879157/2393281250000000 : ℚ), (3714310226913/120781250000000 : ℚ), (6301766177/3118750000 : ℚ)]
            pairLower := ![(-31/224 : ℚ), (-1/29 : ℚ), (701/896 : ℚ)]
            pairUpper := ![(709/10688 : ℚ), (109/704 : ℚ), (143/160 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19658472651/5000000000000 : ℚ),(39316945303/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(294630724967/10000000000000 : ℚ),(36828840621/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(43457286741/10000000000000 : ℚ),(21728643371/5000000000000 : ℚ)⟩, ⟨(475746399/5000000000000 : ℚ),(951492799/10000000000000 : ℚ)⟩, ⟨(2545936264139/5000000000000 : ℚ),(5091872528279/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(359494243/625000000000 : ℚ),(5751907889/10000000000000 : ℚ)⟩, ⟨(59169521433/10000000000000 : ℚ),(29584760717/5000000000000 : ℚ)⟩, ⟨(3671251652889/5000000000000 : ℚ),(7342503305779/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-853453201459/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (12449970842319/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1283922636209/650000000000000 : ℚ), (79263467560917/55550000000000000 : ℚ), (-60994627126181/77500000000000 : ℚ)]
            pairSlope := ![(-1029701797779/35546875000000 : ℚ), (350622499276827/13887500000000000 : ℚ), (202669166243/121093750000 : ℚ)]
            pairLower := ![(-21/136 : ℚ), (-2/43 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(7/128 : ℚ), (97/692 : ℚ), (2101/2560 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25101564747/10000000000000 : ℚ),(6275391187/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(115277507799/5000000000000 : ℚ),(230555015599/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15742623/2441406250 : ℚ),(64481783809/10000000000000 : ℚ)⟩, ⟨(252590003/1000000000000 : ℚ),(2525900031/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3911089821/10000000000000 : ℚ),(1955544911/5000000000000 : ℚ)⟩, ⟨(49658915123/10000000000000 : ℚ),(12414728781/2500000000000 : ℚ)⟩, ⟨(1466366207837/2500000000000 : ℚ),(5865464831349/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-2516315707/640000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (4539871561753/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(232155675861/130000000000000 : ℚ), (35667067266561/27775000000000000 : ℚ), (-247642352182669/310000000000000 : ℚ)]
            pairSlope := ![(-7527511753/284375000000 : ℚ), (318728051158887/13887500000000000 : ℚ), (223918423193/133203125000 : ℚ)]
            pairLower := ![(-21/136 : ℚ), (-2/43 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(7/128 : ℚ), (97/692 : ℚ), (2101/2560 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(898684181/400000000000 : ℚ),(11233552263/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(206357798261/10000000000000 : ℚ),(103178899131/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7341436987/1250000000000 : ℚ),(58731495897/10000000000000 : ℚ)⟩, ⟨(2166677309/10000000000000 : ℚ),(216667731/1000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3382144771/10000000000000 : ℚ),(845536193/2500000000000 : ℚ)⟩, ⟨(22506113971/5000000000000 : ℚ),(45012227943/10000000000000 : ℚ)⟩, ⟨(580780116503/1000000000000 : ℚ),(5807801165031/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-1347157910177/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (16595309355237/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(493582399487/227000000000000 : ℚ), (79263467560917/55550000000000000 : ℚ), (-7498309955213/7500000000000 : ℚ)]
            pairSlope := ![(-522019180013/35468750000000 : ℚ), (350622499276827/13887500000000000 : ℚ), (1114504952693/574218750000 : ℚ)]
            pairLower := ![(-71/544 : ℚ), (-2/43 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(5/64 : ℚ), (97/692 : ℚ), (1127/1280 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19811145737/5000000000000 : ℚ),(1584891659/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61464108723/2000000000000 : ℚ),(2400941747/78125000000 : ℚ)⟩]
            lowerPowers := ![⟨(40952508803/10000000000000 : ℚ),(10238127201/2500000000000 : ℚ)⟩, ⟨(252590003/1000000000000 : ℚ),(2525900031/10000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(49658915123/10000000000000 : ℚ),(12414728781/2500000000000 : ℚ)⟩, ⟨(7091329334341/10000000000000 : ℚ),(3545664667171/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-100141713817/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (6102835633477/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(884947789377/454000000000000 : ℚ), (35667067266561/27775000000000000 : ℚ), (-10192258228861/10000000000000 : ℚ)]
            pairSlope := ![(-237735902161/17734375000000 : ℚ), (318728051158887/13887500000000000 : ℚ), (23422003121/11962890625 : ℚ)]
            pairLower := ![(-71/544 : ℚ), (-2/43 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(5/64 : ℚ), (97/692 : ℚ), (1127/1280 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3576489779/1000000000000 : ℚ),(35764897791/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(277401619703/10000000000000 : ℚ),(34675202463/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3698822449/1000000000000 : ℚ),(36988224491/10000000000000 : ℚ)⟩, ⟨(2166677309/10000000000000 : ℚ),(216667731/1000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(22506113971/5000000000000 : ℚ),(45012227943/10000000000000 : ℚ)⟩, ⟨(3523168034097/5000000000000 : ℚ),(1409267213639/2000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (1/4 : ℚ)

private def cell010LeftUpper : Fin 4 → ℚ := Function.update cell01LeftUpper 0 (29/32 : ℚ)
private def cell010RightLower : Fin 4 → ℚ := Function.update cell0RightLower 0 (29/32 : ℚ)

private def cell0100Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-1708844028857/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (19275957880731/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(4960619806087/13570000000000000 : ℚ), (8523273398289/35957500000000000 : ℚ), (-2276210217023947/1770000000000000 : ℚ)]
          pairSlope := ![(-112628928763/5300781250000 : ℚ), (1404191057841/70229492187500 : ℚ), (1961266603421/864257812500 : ℚ)]
          pairLower := ![(-37/328 : ℚ), (-2/173 : ℚ), (55/64 : ℚ)]
          pairUpper := ![(173/10496 : ℚ), (75/704 : ℚ), (1937/2048 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25130059247/5000000000000 : ℚ),(10052023699/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5577534109/156250000000 : ℚ),(356962182977/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(552478361/200000000000 : ℚ),(27623918051/10000000000000 : ℚ)⟩, ⟨(58892027/10000000000000 : ℚ),(14723007/2500000000000 : ℚ)⟩, ⟨(1660478820617/2500000000000 : ℚ),(6641915282469/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7672381/500000000000 : ℚ),(153447621/10000000000000 : ℚ)⟩, ⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(8603181885889/10000000000000 : ℚ),(860318188589/1000000000000 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-637942606977/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (7119917389013/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4432936241317/13570000000000000 : ℚ), (15205006942649/71915000000000000 : ℚ), (-777066973783993/590000000000000 : ℚ)]
          pairSlope := ![(-1010389259393/53007812500000 : ℚ), (8037008630651/449468750000000 : ℚ), (331244824369/144042968750 : ℚ)]
          pairLower := ![(-37/328 : ℚ), (-2/173 : ℚ), (55/64 : ℚ)]
          pairUpper := ![(173/10496 : ℚ), (75/704 : ℚ), (1937/2048 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11391832267/2500000000000 : ℚ),(45567329069/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(323632608591/10000000000000 : ℚ),(20227038037/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3096076507/1250000000000 : ℚ),(24768612057/10000000000000 : ℚ)⟩, ⟨(9424009/2000000000000 : ℚ),(23560023/5000000000000 : ℚ)⟩, ⟨(1647944101673/2500000000000 : ℚ),(6591776406693/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(124971583/10000000000000 : ℚ),(1952681/156250000000 : ℚ)⟩, ⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(4289622676453/5000000000000 : ℚ),(8579245352907/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-275304922943653/200000000000000 : ℚ), (-17/10 : ℚ), (-2419870416941/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (94560289577559/40000000000000 : ℚ), (27/10 : ℚ), (4799284624557/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(511723824501/860000000000000 : ℚ), (8523273398289/35957500000000000 : ℚ), (-1083722671631/703125000000 : ℚ)]
          pairSlope := ![(-539946387321/53750000000000 : ℚ), (1404191057841/70229492187500 : ℚ), (1786847671631/703125000000 : ℚ)]
          pairLower := ![(-59/656 : ℚ), (-2/173 : ℚ), (119/128 : ℚ)]
          pairUpper := ![(27/656 : ℚ), (75/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1779316483/250000000000 : ℚ),(71172659321/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(2188895592073/2500000000000 : ℚ),(8755582368293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(444378205977/10000000000000 : ℚ),(222189102989/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14985114479/10000000000000 : ℚ),(187313931/125000000000 : ℚ)⟩, ⟨(58892027/10000000000000 : ℚ),(14723007/2500000000000 : ℚ)⟩, ⟨(513322020523/625000000000 : ℚ),(8213152328369/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(907845199/5000000000000 : ℚ),(1815690399/10000000000000 : ℚ)⟩, ⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-22583725833877/16000000000000 : ℚ), (-7/4 : ℚ), (-909220566867/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (191871389193517/80000000000000 : ℚ), (11/4 : ℚ), (8920792839981/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(225011165027/430000000000000 : ℚ), (15205006942649/71915000000000000 : ℚ), (-46400328683/29296875000 : ℚ)]
          pairSlope := ![(-30075798583/3359375000000 : ℚ), (8037008630651/449468750000000 : ℚ), (75697203683/29296875000 : ℚ)]
          pairLower := ![(-59/656 : ℚ), (-2/173 : ℚ), (119/128 : ℚ)]
          pairUpper := ![(27/656 : ℚ), (75/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(64944326203/10000000000000 : ℚ),(16236081551/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8721426781523/10000000000000 : ℚ),(2180356695381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81098116727/2000000000000 : ℚ),(101372645909/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(83030469/62500000000 : ℚ),(13284875041/10000000000000 : ℚ)⟩, ⟨(9424009/2000000000000 : ℚ),(23560023/5000000000000 : ℚ)⟩, ⟨(8183267111607/10000000000000 : ℚ),(1022908388951/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(96748627/625000000000 : ℚ),(1547978033/10000000000000 : ℚ)⟩, ⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (1/8 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-988544729543/40000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (37621957612149/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(49048328297557/123332500000000000 : ℚ), (-335361696650647/65495000000000000 : ℚ), (-4974339069218113/3740000000000000 : ℚ)]
            pairSlope := ![(2133372052413/192707031250000 : ℚ), (84204443927747/1023359375000000 : ℚ), (1692179631927/730468750000 : ℚ)]
            pairLower := ![(-77/2624 : ℚ), (101/1396 : ℚ), (4491/5120 : ℚ)]
            pairUpper := ![(899/10368 : ℚ), (63/352 : ℚ), (973/1024 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145374224931/10000000000000 : ℚ),(36343556233/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(696702918743/10000000000000 : ℚ),(87087864843/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(145664127/2000000000000 : ℚ),(182080159/2500000000000 : ℚ)⟩, ⟨(8326779797/10000000000000 : ℚ),(4163389899/5000000000000 : ℚ)⟩, ⟨(1403871474741/2000000000000 : ℚ),(3509678686853/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2715217939/2000000000000 : ℚ),(424252803/312500000000 : ℚ)⟩, ⟨(96062590089/10000000000000 : ℚ),(9606259009/1000000000000 : ℚ)⟩, ⟨(136117765713/156250000000 : ℚ),(8711537005633/10000000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-376372109111/16000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (2834472811511/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(172362399207523/493330000000000000 : ℚ), (-38929673388491/8186875000000000 : ℚ), (-1274402566308439/935000000000000 : ℚ)]
            pairSlope := ![(37870070894397/3854140625000000 : ℚ), (310353098296483/4093437500000000 : ℚ), (857904752541/365234375000 : ℚ)]
            pairLower := ![(-77/2624 : ℚ), (101/1396 : ℚ), (4491/5120 : ℚ)]
            pairUpper := ![(899/10368 : ℚ), (63/352 : ℚ), (973/1024 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26883722079/2000000000000 : ℚ),(33604652599/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161049591563/2500000000000 : ℚ),(644198366253/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(152629671/2500000000000 : ℚ),(122103737/2000000000000 : ℚ)⟩, ⟨(7302118519/10000000000000 : ℚ),(182552963/250000000000 : ℚ)⟩, ⟨(3486751633809/5000000000000 : ℚ),(6973503267619/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12013731841/10000000000000 : ℚ),(6006865921/5000000000000 : ℚ)⟩, ⟨(22036072629/2500000000000 : ℚ),(88144290517/10000000000000 : ℚ)⟩, ⟨(86893127727/100000000000 : ℚ),(8689312772701/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-1224960678213/40000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (8612042469003/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1083324274843/6175375000000000 : ℚ), (-335361696650647/65495000000000000 : ℚ), (-239722987652/153564453125 : ℚ)]
            pairSlope := ![(81539876892339/3859609375000000 : ℚ), (84204443927747/1023359375000000 : ℚ), (393287440777/153564453125 : ℚ)]
            pairLower := ![(-43/5248 : ℚ), (101/1396 : ℚ), (9611/10240 : ℚ)]
            pairUpper := ![(35/324 : ℚ), (63/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90070638103/5000000000000 : ℚ),(180141276207/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(398705669861/5000000000000 : ℚ),(797411339723/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1162389/500000000000 : ℚ),(23247781/10000000000000 : ℚ)⟩, ⟨(8326779797/10000000000000 : ℚ),(4163389899/5000000000000 : ℚ)⟩, ⟨(8426850236891/10000000000000 : ℚ),(2106712559223/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(24576056239/10000000000000 : ℚ),(307200703/125000000000 : ℚ)⟩, ⟨(96062590089/10000000000000 : ℚ),(9606259009/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-2341196209181/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (16285519974053/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(77424235665001/494030000000000000 : ℚ), (-38929673388491/8186875000000000 : ℚ), (-985559974599/614257812500 : ℚ)]
            pairSlope := ![(72961868857779/3859609375000000 : ℚ), (310353098296483/4093437500000000 : ℚ), (1599817787099/614257812500 : ℚ)]
            pairLower := ![(-43/5248 : ℚ), (101/1396 : ℚ), (9611/10240 : ℚ)]
            pairUpper := ![(35/324 : ℚ), (63/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83614150327/5000000000000 : ℚ),(33445660131/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(740250907911/10000000000000 : ℚ),(92531363489/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18283327/10000000000000 : ℚ),(285677/156250000000 : ℚ)⟩, ⟨(7302118519/10000000000000 : ℚ),(182552963/250000000000 : ℚ)⟩, ⟨(84001822129/100000000000 : ℚ),(8400182212901/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(10994066213/5000000000000 : ℚ),(21988132427/10000000000000 : ℚ)⟩, ⟨(22036072629/2500000000000 : ℚ),(88144290517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-4827178248723/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (37065785550129/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(767539364967827/2064740000000000000 : ℚ), (-259475921933353/63355000000000000 : ℚ), (-20385194766799161/15590000000000000 : ℚ)]
            pairSlope := ![(47833364031441/3226156250000000 : ℚ), (578971751726217/7919375000000000 : ℚ), (1744872525269/761230468750 : ℚ)]
            pairLower := ![(-959/42368 : ℚ), (89/1384 : ℚ), (2227/2560 : ℚ)]
            pairUpper := ![(505/5248 : ℚ), (59/348 : ℚ), (3875/4096 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141975830843/10000000000000 : ℚ),(35493957711/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(686403436113/10000000000000 : ℚ),(343201718057/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(90333273/2500000000000 : ℚ),(361333093/10000000000000 : ℚ)⟩, ⟨(1211478107/2000000000000 : ℚ),(757173817/1250000000000 : ℚ)⟩, ⟨(858038337347/1250000000000 : ℚ),(6864306698777/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(17984707947/10000000000000 : ℚ),(4496176987/2500000000000 : ℚ)⟩, ⟨(82992046269/10000000000000 : ℚ),(8299204627/1000000000000 : ℚ)⟩, ⟨(1721835844809/2000000000000 : ℚ),(4304589612023/5000000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-1837063646499/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (2791347293801/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1697514066329/5161850000000000 : ℚ), (-240120747812533/63355000000000000 : ℚ), (-4176771786478177/3118000000000000 : ℚ)]
            pairSlope := ![(10652632216893/806539062500000 : ℚ), (16618274582277/247480468750000 : ℚ), (1768691561223/761230468750 : ℚ)]
            pairLower := ![(-959/42368 : ℚ), (89/1384 : ℚ), (2227/2560 : ℚ)]
            pairUpper := ![(505/5248 : ℚ), (59/348 : ℚ), (3875/4096 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131218831891/10000000000000 : ℚ),(32804707973/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(634397112227/10000000000000 : ℚ),(158599278057/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(298983189/10000000000000 : ℚ),(29898319/1000000000000 : ℚ)⟩, ⟨(5280782377/10000000000000 : ℚ),(2640391189/5000000000000 : ℚ)⟩, ⟨(1704161308909/2500000000000 : ℚ),(6816645235637/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15998094849/10000000000000 : ℚ),(319961897/200000000000 : ℚ)⟩, ⟨(15189032341/2000000000000 : ℚ),(37972580853/5000000000000 : ℚ)⟩, ⟨(8585336796859/10000000000000 : ℚ),(429266839843/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-1216098721149/40000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (8572761500643/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3679520587301/376690000000000000 : ℚ), (-259475921933353/63355000000000000 : ℚ), (-1010064315491/650390625000 : ℚ)]
            pairSlope := ![(3928566912503/147144531250000 : ℚ), (578971751726217/7919375000000000 : ℚ), (1660454940491/650390625000 : ℚ)]
            pairLower := ![(-31/84736 : ℚ), (89/1384 : ℚ), (4787/5120 : ℚ)]
            pairUpper := ![(39/328 : ℚ), (59/348 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89419023613/5000000000000 : ℚ),(178838047227/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(396887106511/5000000000000 : ℚ),(793774213023/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2629/5000000000000 : ℚ),(5259/10000000000000 : ℚ)⟩, ⟨(1211478107/2000000000000 : ℚ),(757173817/1250000000000 : ℚ)⟩, ⟨(2084886264877/2500000000000 : ℚ),(8339545059509/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(497548117/156250000000 : ℚ),(31843079489/10000000000000 : ℚ)⟩, ⟨(82992046269/10000000000000 : ℚ),(8299204627/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-2323946369063/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (16209059391107/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(18193137976103/2071795000000000000 : ℚ), (-240120747812533/63355000000000000 : ℚ), (-10380591631/6503906250 : ℚ)]
            pairSlope := ![(388495860710087/16185898437500000 : ℚ), (16618274582277/247480468750000 : ℚ), (16884497881/6503906250 : ℚ)]
            pairLower := ![(-31/84736 : ℚ), (89/1384 : ℚ), (4787/5120 : ℚ)]
            pairUpper := ![(39/328 : ℚ), (59/348 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165996169217/10000000000000 : ℚ),(82998084609/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184193856717/2500000000000 : ℚ),(736775426869/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(177/500000000000 : ℚ),(3541/10000000000000 : ℚ)⟩, ⟨(5280782377/10000000000000 : ℚ),(2640391189/5000000000000 : ℚ)⟩, ⟨(8311550211899/10000000000000 : ℚ),(83115502119/100000000000 : ℚ)⟩]
            upperPowers := ![⟨(28626918337/10000000000000 : ℚ),(14313459169/5000000000000 : ℚ)⟩, ⟨(15189032341/2000000000000 : ℚ),(37972580853/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell010LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0100Data) reserveBounds (by decide +kernel)

private def cell0101Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-1043743538947/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (2826420861969/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(13193849105197/73854000000000000 : ℚ), (19202487768883/46850000000000000 : ℚ), (-4967377699307799/3910000000000000 : ℚ)]
          pairSlope := ![(-8714914708171/360615234375000 : ℚ), (3155411946819/366015625000000 : ℚ), (13758933013399/6109375000000 : ℚ)]
          pairLower := ![(-13/112 : ℚ), (-1/29 : ℚ), (383/448 : ℚ)]
          pairUpper := ![(313/42752 : ℚ), (113/1408 : ℚ), (603/640 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30698339379/10000000000000 : ℚ),(1534916969/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(261705635367/10000000000000 : ℚ),(32713204421/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14918611151/5000000000000 : ℚ),(29837222303/10000000000000 : ℚ)⟩, ⟨(562983167/5000000000000 : ℚ),(225193267/2000000000000 : ℚ)⟩, ⟨(163729170133/250000000000 : ℚ),(6549166805321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8577433/5000000000000 : ℚ),(17154867/10000000000000 : ℚ)⟩, ⟨(2203507967/2000000000000 : ℚ),(2754384959/2500000000000 : ℚ)⟩, ⟨(8514728664377/10000000000000 : ℚ),(4257364332189/5000000000000 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-386107296803/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (5172504125833/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(5916586716199/36927000000000000 : ℚ), (16792529878131/46850000000000000 : ℚ), (-5086244637191213/3910000000000000 : ℚ)]
          pairSlope := ![(-6260681858809/288492187500000 : ℚ), (1397299989569/183007812500000 : ℚ), (13939643875829/6109375000000 : ℚ)]
          pairLower := ![(-13/112 : ℚ), (-1/29 : ℚ), (383/448 : ℚ)]
          pairUpper := ![(313/42752 : ℚ), (113/1408 : ℚ), (603/640 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27579092627/10000000000000 : ℚ),(6894773157/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(235113823901/10000000000000 : ℚ),(117556911951/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26791353609/10000000000000 : ℚ),(2679135361/1000000000000 : ℚ)⟩, ⟨(475746399/5000000000000 : ℚ),(951492799/10000000000000 : ℚ)⟩, ⟨(3249017826833/5000000000000 : ℚ),(6498035653667/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3353951/2500000000000 : ℚ),(2683161/2000000000000 : ℚ)⟩, ⟨(97119943/100000000000 : ℚ),(9711994301/10000000000000 : ℚ)⟩, ⟨(8489413350213/10000000000000 : ℚ),(4244706675107/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-919327040113/40000000000000 : ℚ), (-275304922943653/200000000000000 : ℚ), (-17/10 : ℚ), (-1564995616961/200000000000000 : ℚ)]
          slope := ![(-35941111432047/200000000000000 : ℚ), (94560289577559/40000000000000 : ℚ), (27/10 : ℚ), (3647546606007/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(3160737401419/6650000000000000 : ℚ), (19202487768883/46850000000000000 : ℚ), (-4876091368/3173828125 : ℚ)]
          pairSlope := ![(-665492132443/51953125000000 : ℚ), (3155411946819/366015625000000 : ℚ), (8049919493/3173828125 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (-1/29 : ℚ), (831/896 : ℚ)]
          pairUpper := ![(41/1336 : ℚ), (113/1408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(920585657/200000000000 : ℚ),(46029282851/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(2188895592073/2500000000000 : ℚ),(8755582368293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(84433949213/2500000000000 : ℚ),(337735796853/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(562983167/5000000000000 : ℚ),(225193267/2000000000000 : ℚ)⟩, ⟨(8160018401599/10000000000000 : ℚ),(5100011501/6250000000 : ℚ)⟩]
          upperPowers := ![⟨(410968921/5000000000000 : ℚ),(821937843/10000000000000 : ℚ)⟩, ⟨(2203507967/2000000000000 : ℚ),(2754384959/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1747742012783/80000000000000 : ℚ), (-22583725833877/16000000000000 : ℚ), (-7/4 : ℚ), (-583290764249/80000000000000 : ℚ)]
          slope := ![(-13520993153701/80000000000000 : ℚ), (191871389193517/80000000000000 : ℚ), (11/4 : ℚ), (6725469860483/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2788067702159/6650000000000000 : ℚ), (16792529878131/46850000000000000 : ℚ), (-801642934749/507812500000 : ℚ)]
          pairSlope := ![(-2371460744747/207812500000000 : ℚ), (1397299989569/183007812500000 : ℚ), (1309455434749/507812500000 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (-1/29 : ℚ), (831/896 : ℚ)]
          pairUpper := ![(41/1336 : ℚ), (113/1408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1301988313/312500000000 : ℚ),(41663626017/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8721426781523/10000000000000 : ℚ),(2180356695381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76425793869/2500000000000 : ℚ),(305703175477/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(475746399/5000000000000 : ℚ),(951492799/10000000000000 : ℚ)⟩, ⟨(8129349378929/10000000000000 : ℚ),(812934937893/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(345269209/5000000000000 : ℚ),(690538419/10000000000000 : ℚ)⟩, ⟨(97119943/100000000000 : ℚ),(9711994301/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (59/64 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-784083602809/40000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (32514664045743/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(11993689675491/28075600000000000 : ℚ), (-118505021918879/41185000000000000 : ℚ), (-9561765835838241/7326250000000000 : ℚ)]
            pairSlope := ![(61037412398973/5483515625000000 : ℚ), (77911837557851/1287031250000000 : ℚ), (13105626326829/5723632812500 : ℚ)]
            pairLower := ![(-41/1328 : ℚ), (149/2776 : ℚ), (12887/14848 : ℚ)]
            pairUpper := ![(1877/21376 : ℚ), (109/704 : ℚ), (303/320 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7206650761/625000000000 : ℚ),(115306412177/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(301061704127/5000000000000 : ℚ),(120424681651/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(417687631/5000000000000 : ℚ),(835375263/10000000000000 : ℚ)⟩, ⟨(3718522193/10000000000000 : ℚ),(1859261097/5000000000000 : ℚ)⟩, ⟨(6821917264691/10000000000000 : ℚ),(1705479316173/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(14045983241/10000000000000 : ℚ),(7022991621/5000000000000 : ℚ)⟩, ⟨(32476959901/5000000000000 : ℚ),(64953919803/10000000000000 : ℚ)⟩, ⟨(1725917972299/2000000000000 : ℚ),(1078698732687/1250000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-1486243239359/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (12195976797323/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(65886784127587/175472500000000000 : ℚ), (-218106672650053/82370000000000000 : ℚ), (-78362860401130851/58610000000000000 : ℚ)]
            pairSlope := ![(10844241492099/1096703125000000 : ℚ), (71195836951569/1287031250000000 : ℚ), (53136562152299/22894531250000 : ℚ)]
            pairLower := ![(-41/1328 : ℚ), (149/2776 : ℚ), (12887/14848 : ℚ)]
            pairUpper := ![(1877/21376 : ℚ), (109/704 : ℚ), (303/320 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106160231381/10000000000000 : ℚ),(53080115691/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8661915339/156250000000 : ℚ),(554362581697/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(702038451/10000000000000 : ℚ),(175509613/2500000000000 : ℚ)⟩, ⟨(1606307631/5000000000000 : ℚ),(3212615263/10000000000000 : ℚ)⟩, ⟨(6773773044793/10000000000000 : ℚ),(3386886522397/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3109345959/2500000000000 : ℚ),(12437383837/10000000000000 : ℚ)⟩, ⟨(59169521433/10000000000000 : ℚ),(29584760717/5000000000000 : ℚ)⟩, ⟨(268939634107/312500000000 : ℚ),(344242731657/400000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-4970488481249/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (37754881930233/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(142661903071/661218750000000 : ℚ), (-118505021918879/41185000000000000 : ℚ), (-5939664899819/3830078125000 : ℚ)]
            pairSlope := ![(35090663272891/1653046875000000 : ℚ), (77911837557851/1287031250000000 : ℚ), (9769743024819/3830078125000 : ℚ)]
            pairLower := ![(-53/5312 : ℚ), (149/2776 : ℚ), (27735/29696 : ℚ)]
            pairUpper := ![(73/668 : ℚ), (109/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73095418841/5000000000000 : ℚ),(146190837683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(699164480189/10000000000000 : ℚ),(69916448019/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(39568361/10000000000000 : ℚ),(19784181/5000000000000 : ℚ)⟩, ⟨(3718522193/10000000000000 : ℚ),(1859261097/5000000000000 : ℚ)⟩, ⟨(2078890386861/2500000000000 : ℚ),(1663112309489/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(25355680671/10000000000000 : ℚ),(792365021/312500000000 : ℚ)⟩, ⟨(32476959901/5000000000000 : ℚ),(64953919803/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-1892627866483/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (2844782534891/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(25494196135793/132243750000000000 : ℚ), (-218106672650053/82370000000000000 : ℚ), (-30520658276213/19150390625000 : ℚ)]
            pairSlope := ![(314192240353099/16530468750000000 : ℚ), (71195836951569/1287031250000000 : ℚ), (49671048901213/19150390625000 : ℚ)]
            pairLower := ![(-53/5312 : ℚ), (149/2776 : ℚ), (27735/29696 : ℚ)]
            pairUpper := ![(73/668 : ℚ), (109/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135187704747/10000000000000 : ℚ),(33796926187/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(323270742601/5000000000000 : ℚ),(646541485203/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3928339/1250000000000 : ℚ),(31426713/10000000000000 : ℚ)⟩, ⟨(1606307631/5000000000000 : ℚ),(3212615263/10000000000000 : ℚ)⟩, ⟨(4143602605151/5000000000000 : ℚ),(8287205210303/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(22698784071/10000000000000 : ℚ),(2837348009/1250000000000 : ℚ)⟩, ⟨(59169521433/10000000000000 : ℚ),(29584760717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-3349998288511/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (29449861356141/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(144644129342781/350500000000000000 : ℚ), (-19956608896277/10172500000000000 : ℚ), (-10686821640635337/8237000000000000 : ℚ)]
            pairSlope := ![(26885662645723/2738281250000000 : ℚ), (7992705347583/158945312500000 : ℚ), (73400857144601/32175781250000 : ℚ)]
            pairLower := ![(-29/896 : ℚ), (5/116 : ℚ), (3103/3584 : ℚ)]
            pairUpper := ![(3611/43136 : ℚ), (201/1408 : ℚ), (877/928 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3941174457/400000000000 : ℚ),(49264680713/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(545367802891/10000000000000 : ℚ),(136341950723/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(948949209/10000000000000 : ℚ),(94894921/1000000000000 : ℚ)⟩, ⟨(2056754427/10000000000000 : ℚ),(514188607/2500000000000 : ℚ)⟩, ⟨(3388341661787/5000000000000 : ℚ),(271067332943/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(6173004203/5000000000000 : ℚ),(12346008407/10000000000000 : ℚ)⟩, ⟨(52167759741/10000000000000 : ℚ),(26083879871/5000000000000 : ℚ)⟩, ⟨(8584586208909/10000000000000 : ℚ),(858458620891/1000000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-1266302640481/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (2202855348243/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(63395053906781/175250000000000000 : ℚ), (-73055141357137/40690000000000000 : ℚ), (-54733505496807881/41185000000000000 : ℚ)]
            pairSlope := ![(745049025553/85571289062500 : ℚ), (1453744953309/31789062500000 : ℚ), (92990696402261/40219726562500 : ℚ)]
            pairLower := ![(-29/896 : ℚ), (5/116 : ℚ), (3103/3584 : ℚ)]
            pairUpper := ![(3611/43136 : ℚ), (201/1408 : ℚ), (877/928 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22612547151/2500000000000 : ℚ),(18090037721/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(250324471391/5000000000000 : ℚ),(500648942783/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(99921163/1250000000000 : ℚ),(159873861/2000000000000 : ℚ)⟩, ⟨(878775713/5000000000000 : ℚ),(1757551427/10000000000000 : ℚ)⟩, ⟨(6728029393321/10000000000000 : ℚ),(3364014696661/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1363251431/1250000000000 : ℚ),(10906011449/10000000000000 : ℚ)⟩, ⟨(1479046673/312500000000 : ℚ),(47329493537/10000000000000 : ℚ)⟩, ⟨(8560358386469/10000000000000 : ℚ),(856035838647/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-4295239375267/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (6887747650113/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3887904037553/16725000000000000 : ℚ), (-19956608896277/10172500000000000 : ℚ), (-3636671094103/2348632812500 : ℚ)]
            pairSlope := ![(7571457619741/391992187500000 : ℚ), (7992705347583/158945312500000 : ℚ), (5985303906603/2348632812500 : ℚ)]
            pairLower := ![(-3/256 : ℚ), (5/116 : ℚ), (6687/7168 : ℚ)]
            pairUpper := ![(141/1348 : ℚ), (201/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(126330569859/10000000000000 : ℚ),(6316528493/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(637754412047/10000000000000 : ℚ),(39859650753/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(2056754427/10000000000000 : ℚ),(514188607/2500000000000 : ℚ)⟩, ⟨(8289913169541/10000000000000 : ℚ),(4144956584771/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(22528324609/10000000000000 : ℚ),(2252832461/1000000000000 : ℚ)⟩, ⟨(52167759741/10000000000000 : ℚ),(26083879871/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-1631094938449/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (12939541916257/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(6928778255303/33450000000000000 : ℚ), (-73055141357137/40690000000000000 : ℚ), (-202014393453/126953125000 : ℚ)]
            pairSlope := ![(6765164551283/391992187500000 : ℚ), (1453744953309/31789062500000 : ℚ), (328967518453/126953125000 : ℚ)]
            pairLower := ![(-3/256 : ℚ), (5/116 : ℚ), (6687/7168 : ℚ)]
            pairUpper := ![(141/1348 : ℚ), (201/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29126695329/2500000000000 : ℚ),(116506781317/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(588160996193/10000000000000 : ℚ),(294080498097/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(878775713/5000000000000 : ℚ),(1757551427/10000000000000 : ℚ)⟩, ⟨(516323230511/625000000000 : ℚ),(8261171688177/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(10061792587/5000000000000 : ℚ),(804943407/400000000000 : ℚ)⟩, ⟨(1479046673/312500000000 : ℚ),(47329493537/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell010RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0101Data) reserveBounds (by decide +kernel)

private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  covered_rational_split 0 cell0100Proof cell0101Proof

private def cell011Data : CertificateTree :=
  (.split 0 (29/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-2864202891163/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (26683497092079/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2014729071157/853750000000000 : ℚ), (1429942562887/1230000000000000 : ℚ), (-167208883571153/134000000000000 : ℚ)]
          pairSlope := ![(971791018131/213437500000000 : ℚ), (5694165759833/153750000000000 : ℚ), (182225558769/81787109375 : ℚ)]
          pairLower := ![(-263/2672 : ℚ), (-1/34 : ℚ), (27/32 : ℚ)]
          pairUpper := ![(11/96 : ℚ), (55/344 : ℚ), (1929/2048 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(84241261503/10000000000000 : ℚ),(1316269711/156250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(247069417519/5000000000000 : ℚ),(494138835039/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3823420737/2000000000000 : ℚ),(9558551843/5000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(70838844203/10000000000000 : ℚ),(17709711051/2500000000000 : ℚ)⟩, ⟨(2126895498529/2500000000000 : ℚ),(8507581994117/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-215906982023/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (9950741895897/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(72077168913607/34150000000000000 : ℚ), (2922876100571/2767500000000000 : ℚ), (-855779055288037/670000000000000 : ℚ)]
          pairSlope := ![(4425184673439/1067187500000000 : ℚ), (233992083179/6918750000000 : ℚ), (2214748848263/981445312500 : ℚ)]
          pairLower := ![(-263/2672 : ℚ), (-1/34 : ℚ), (27/32 : ℚ)]
          pairUpper := ![(11/96 : ℚ), (55/344 : ℚ), (1929/2048 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15421927287/2000000000000 : ℚ),(19277409109/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(452306449813/10000000000000 : ℚ),(226153224907/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1702464483/1000000000000 : ℚ),(17024644831/10000000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(64634096011/10000000000000 : ℚ),(16158524003/2500000000000 : ℚ)⟩, ⟨(1696431206403/2000000000000 : ℚ),(530134752001/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-3927000232111/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (32549025328767/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(270095996098751/119545000000000000 : ℚ), (1429942562887/1230000000000000 : ℚ), (-595309027223/390625000000 : ℚ)]
          pairSlope := ![(35768501047167/1867890625000000 : ℚ), (5694165759833/153750000000000 : ℚ), (985934027223/390625000000 : ℚ)]
          pairLower := ![(-391/5344 : ℚ), (-1/34 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(47/336 : ℚ), (55/344 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4620000273/400000000000 : ℚ),(57750003413/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60275972831/1000000000000 : ℚ),(602759728311/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8582974681/10000000000000 : ℚ),(4291487341/5000000000000 : ℚ)⟩, ⟨(91604527/1250000000000 : ℚ),(732836217/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9875933641/2000000000000 : ℚ),(24689834103/5000000000000 : ℚ)⟩, ⟨(70838844203/10000000000000 : ℚ),(17709711051/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-297756965833/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (12209244708771/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(242850254566479/119545000000000000 : ℚ), (2922876100571/2767500000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
          pairSlope := ![(130542550433421/7471562500000000 : ℚ), (233992083179/6918750000000 : ℚ), (1002227208449/390625000000 : ℚ)]
          pairLower := ![(-391/5344 : ℚ), (-1/34 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(47/336 : ℚ), (55/344 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10634177351/1000000000000 : ℚ),(106341773511/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27748283429/500000000000 : ℚ),(554965668581/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1882753031/2500000000000 : ℚ),(60248097/80000000000 : ℚ)⟩, ⟨(614374211/10000000000000 : ℚ),(153593553/2500000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(44754436827/10000000000000 : ℚ),(11188609207/2500000000000 : ℚ)⟩, ⟨(64634096011/10000000000000 : ℚ),(16158524003/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.split 2 (-5/32 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-977374933033/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (13559443369533/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2461787054147/5610000000000000 : ℚ), (5286695284457/13190000000000000 : ℚ), (-5768804649167237/4670000000000000 : ℚ)]
            pairSlope := ![(-23374707569/1289062500000 : ℚ), (5254151573339/1648750000000000 : ℚ), (100933488531/45605468750 : ℚ)]
            pairLower := ![(-29/272 : ℚ), (-2/43 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(97/4352 : ℚ), (89/1384 : ℚ), (4787/5120 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14373160779/5000000000000 : ℚ),(28746321559/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251100803139/10000000000000 : ℚ),(12555040157/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11860651841/5000000000000 : ℚ),(23721303683/10000000000000 : ℚ)⟩, ⟨(252590003/1000000000000 : ℚ),(2525900031/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(346596113/10000000000000 : ℚ),(173298057/5000000000000 : ℚ)⟩, ⟨(1211478107/2000000000000 : ℚ),(757173817/1250000000000 : ℚ)⟩, ⟨(2084886264877/2500000000000 : ℚ),(8339545059509/10000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-361116243401/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (4956869570213/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2190287094257/5610000000000000 : ℚ), (11454539843837/32975000000000000 : ℚ), (-5903818726782389/4670000000000000 : ℚ)]
            pairSlope := ![(-4184582257/257812500000 : ℚ), (5791456900213/2060937500000000 : ℚ), (2044143028147/912109375000 : ℚ)]
            pairLower := ![(-29/272 : ℚ), (-2/43 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(97/4352 : ℚ), (89/1384 : ℚ), (4787/5120 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3224252173/1250000000000 : ℚ),(5158803477/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(225312253191/10000000000000 : ℚ),(28164031649/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1325592461/625000000000 : ℚ),(21209479377/10000000000000 : ℚ)⟩, ⟨(2166677309/10000000000000 : ℚ),(216667731/1000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(286568091/10000000000000 : ℚ),(71642023/2500000000000 : ℚ)⟩, ⟨(5280782377/10000000000000 : ℚ),(2640391189/5000000000000 : ℚ)⟩, ⟨(8311550211899/10000000000000 : ℚ),(83115502119/100000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-3492894996003/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (30234676831821/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1159008737431/2724000000000000 : ℚ), (-2713726863139/2012187500000000 : ℚ), (-1375714234012933/1085000000000000 : ℚ)]
            pairSlope := ![(346802711381/21281250000000 : ℚ), (181290184123639/4024375000000000 : ℚ), (381288011527/169531250000 : ℚ)]
            pairLower := ![(-257/10880 : ℚ), (11/344 : ℚ), (219/256 : ℚ)]
            pairUpper := ![(13/128 : ℚ), (97/692 : ℚ), (2407/2560 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102732205763/10000000000000 : ℚ),(25683051441/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(559901422811/10000000000000 : ℚ),(139975355703/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(202717583/5000000000000 : ℚ),(405435167/10000000000000 : ℚ)⟩, ⟨(918443521/10000000000000 : ℚ),(459221761/5000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(49658915123/10000000000000 : ℚ),(12414728781/2500000000000 : ℚ)⟩, ⟨(4233577766593/5000000000000 : ℚ),(8467155533187/10000000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-1321339447621/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (11316548890493/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(5140739734361/13620000000000000 : ℚ), (-79208200889701/64390000000000000 : ℚ), (-80490229857773/62000000000000 : ℚ)]
            pairSlope := ![(309760308557/21281250000000 : ℚ), (329094098115151/8048750000000000 : ℚ), (275914179083/121093750000 : ℚ)]
            pairLower := ![(-257/10880 : ℚ), (11/344 : ℚ), (219/256 : ℚ)]
            pairUpper := ![(13/128 : ℚ), (97/692 : ℚ), (2407/2560 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47190694557/5000000000000 : ℚ),(18876277823/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(514388585931/10000000000000 : ℚ),(128597146483/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(336191421/10000000000000 : ℚ),(168095711/5000000000000 : ℚ)⟩, ⟨(773204133/10000000000000 : ℚ),(386602067/5000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(22506113971/5000000000000 : ℚ),(45012227943/10000000000000 : ℚ)⟩, ⟨(1688221159767/2000000000000 : ℚ),(2110276449709/2500000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-5/32 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-275304922943653/200000000000000 : ℚ), (-17/10 : ℚ), (-1536024098641/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (94560289577559/40000000000000 : ℚ), (27/10 : ℚ), (18024422092767/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(13536327341/22187500000000 : ℚ), (5286695284457/13190000000000000 : ℚ), (-595309027223/390625000000 : ℚ)]
            pairSlope := ![(-78512904533/11093750000000 : ℚ), (5254151573339/1648750000000000 : ℚ), (985934027223/390625000000 : ℚ)]
            pairLower := ![(-45/544 : ℚ), (-2/43 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(13/272 : ℚ), (89/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4517717937/1000000000000 : ℚ),(45177179371/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(2188895592073/2500000000000 : ℚ),(8755582368293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33378559431/1000000000000 : ℚ),(333785594311/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11955197581/10000000000000 : ℚ),(5977598791/5000000000000 : ℚ)⟩, ⟨(252590003/1000000000000 : ℚ),(2525900031/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2718385283/10000000000000 : ℚ),(679596321/2500000000000 : ℚ)⟩, ⟨(1211478107/2000000000000 : ℚ),(757173817/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-22583725833877/16000000000000 : ℚ), (-7/4 : ℚ), (-572294700303/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (191871389193517/80000000000000 : ℚ), (11/4 : ℚ), (6644508268827/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(75898025427/142000000000000 : ℚ), (11454539843837/32975000000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
            pairSlope := ![(-139732060541/22187500000000 : ℚ), (5791456900213/2060937500000000 : ℚ), (1002227208449/390625000000 : ℚ)]
            pairLower := ![(-45/544 : ℚ), (-2/43 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(13/272 : ℚ), (89/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40878192877/10000000000000 : ℚ),(20439096439/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8721426781523/10000000000000 : ℚ),(2180356695381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37752887891/1250000000000 : ℚ),(302023103129/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10554494519/10000000000000 : ℚ),(263862363/250000000000 : ℚ)⟩, ⟨(2166677309/10000000000000 : ℚ),(216667731/1000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1167480773/5000000000000 : ℚ),(2334961547/10000000000000 : ℚ)⟩, ⟨(5280782377/10000000000000 : ℚ),(2640391189/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-4572138012749/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (35820390577257/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(75212682931/1720625000000000 : ℚ), (-2713726863139/2012187500000000 : ℚ), (-1110695479559/722656250000 : ℚ)]
            pairSlope := ![(123917612831/4301562500000 : ℚ), (181290184123639/4024375000000000 : ℚ), (1833351729559/722656250000 : ℚ)]
            pairLower := ![(-33/21760 : ℚ), (11/344 : ℚ), (475/512 : ℚ)]
            pairUpper := ![(1/8 : ℚ), (97/692 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16809330929/1250000000000 : ℚ),(134474647433/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132668113249/2000000000000 : ℚ),(331670283123/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(61129/2500000000000 : ℚ),(244517/10000000000000 : ℚ)⟩, ⟨(918443521/10000000000000 : ℚ),(459221761/5000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(49658915123/10000000000000 : ℚ),(12414728781/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-1738255622681/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (13474244722279/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1084448787133/27530000000000000 : ℚ), (-79208200889701/64390000000000000 : ℚ), (-1141267055761/722656250000 : ℚ)]
            pairSlope := ![(279202385529/10753906250000 : ℚ), (329094098115151/8048750000000000 : ℚ), (1863923305761/722656250000 : ℚ)]
            pairLower := ![(-33/21760 : ℚ), (11/344 : ℚ), (475/512 : ℚ)]
            pairUpper := ![(1/8 : ℚ), (97/692 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(485004359/39062500000 : ℚ),(24832223181/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(306232834597/5000000000000 : ℚ),(122493133839/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(88373/5000000000000 : ℚ),(176747/10000000000000 : ℚ)⟩, ⟨(773204133/10000000000000 : ℚ),(386602067/5000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(22506113971/5000000000000 : ℚ),(45012227943/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/4 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 0 (29/32 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-11447110206327/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (63838975917501/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4063976388317/2910000000000000 : ℚ), (-385904362950537/13982500000000000 : ℚ), (-2110990154367823/2010000000000000 : ℚ)]
          pairSlope := ![(8405283726929/90937500000000 : ℚ), (81210113192703/349562500000000 : ℚ), (98570473402/49072265625 : ℚ)]
          pairLower := ![(5/328 : ℚ), (97/692 : ℚ), (487/640 : ℚ)]
          pairUpper := ![(311/1312 : ℚ), (57/176 : ℚ), (235/256 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(336679711949/10000000000000 : ℚ),(6733594239/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1182203257731/10000000000000 : ℚ),(295550814433/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(31067023/2500000000000 : ℚ),(124268093/10000000000000 : ℚ)⟩, ⟨(49658915123/10000000000000 : ℚ),(12414728781/2500000000000 : ℚ)⟩, ⟨(597795000389/1250000000000 : ℚ),(4782360003113/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(205131188261/10000000000000 : ℚ),(102565594131/5000000000000 : ℚ)⟩, ⟨(476406751133/10000000000000 : ℚ),(238203375567/5000000000000 : ℚ)⟩, ⟨(992076893997/1250000000000 : ℚ),(7936615151977/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-4426609608509/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (24425365564919/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1893179021503/1455000000000000 : ℚ), (-1477988576885453/55930000000000000 : ℚ), (-2154216941703811/2010000000000000 : ℚ)]
          pairSlope := ![(7822173693389/90937500000000 : ℚ), (771250928928667/3495625000000000 : ℚ), (199077878051/98144531250 : ℚ)]
          pairLower := ![(5/328 : ℚ), (97/692 : ℚ), (487/640 : ℚ)]
          pairUpper := ![(311/1312 : ℚ), (57/176 : ℚ), (235/256 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(158093200303/5000000000000 : ℚ),(316186400607/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(555121944657/5000000000000 : ℚ),(222048777863/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(100812513/10000000000000 : ℚ),(50406257/5000000000000 : ℚ)⟩, ⟨(22506113971/5000000000000 : ℚ),(45012227943/10000000000000 : ℚ)⟩, ⟨(1179369042093/2500000000000 : ℚ),(4717476168373/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(95442768371/5000000000000 : ℚ),(190885536743/10000000000000 : ℚ)⟩, ⟨(450293851131/10000000000000 : ℚ),(112573462783/2500000000000 : ℚ)⟩, ⟨(1975680554297/2500000000000 : ℚ),(7902722217189/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-9551760049257/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (11392503565581/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-47602280916653/40720000000000000 : ℚ), (-3134087410593/149680000000000 : ℚ), (-7329121761562323/7130000000000000 : ℚ)]
          pairSlope := ![(111904408400449/1272500000000000 : ℚ), (23499747699791/116937500000000 : ℚ), (22084531061957/11140625000000 : ℚ)]
          pairLower := ![(3/224 : ℚ), (7/58 : ℚ), (675/896 : ℚ)]
          pairUpper := ![(1235/5344 : ℚ), (107/352 : ℚ), (73/80 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140467059547/5000000000000 : ℚ),(56186823819/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1054861441257/10000000000000 : ℚ),(527430720629/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(43805409/5000000000000 : ℚ),(87610819/10000000000000 : ℚ)⟩, ⟨(8287988391/2500000000000 : ℚ),(6630390713/2000000000000 : ℚ)⟩, ⟨(4654666400153/10000000000000 : ℚ),(2327333200077/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9577041653/500000000000 : ℚ),(191540833061/10000000000000 : ℚ)⟩, ⟨(401486557009/10000000000000 : ℚ),(40148655701/1000000000000 : ℚ)⟩, ⟨(1952399852251/2500000000000 : ℚ),(1561919881801/2000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-3681314963057/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (4344287389893/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-88573973972853/81440000000000000 : ℚ), (-373491051002473/18710000000000000 : ℚ), (-7476291666185751/7130000000000000 : ℚ)]
          pairSlope := ![(208014492963249/2545000000000000 : ℚ), (27789197595753/146171875000000 : ℚ), (4458596194983/2228125000000 : ℚ)]
          pairLower := ![(3/224 : ℚ), (7/58 : ℚ), (675/896 : ℚ)]
          pairUpper := ![(1235/5344 : ℚ), (107/352 : ℚ), (73/80 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65737767197/2500000000000 : ℚ),(262951068789/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(987338043157/10000000000000 : ℚ),(493669021579/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(70615721/10000000000000 : ℚ),(35307861/5000000000000 : ℚ)⟩, ⟨(3728229519/1250000000000 : ℚ),(29825836153/10000000000000 : ℚ)⟩, ⟨(4589214411347/10000000000000 : ℚ),(1147303602837/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(89006434021/5000000000000 : ℚ),(178012868043/10000000000000 : ℚ)⟩, ⟨(756559449/20000000000 : ℚ),(378279724501/10000000000000 : ℚ)⟩, ⟨(971740747399/1250000000000 : ℚ),(7773925979193/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (29/32 : ℚ)
      (.split 2 (1/32 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-449612282709/8000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (63110366233929/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7813645840909/1870000000000000 : ℚ), (-38013150282703/1992500000000000 : ℚ), (-856679082829/597656250000 : ℚ)]
            pairSlope := ![(615329229303/7304687500000 : ℚ), (2136090262361/12453125000000 : ℚ), (1454335332829/597656250000 : ℚ)]
            pairLower := ![(71/1312 : ℚ), (97/692 : ℚ), (1127/1280 : ℚ)]
            pairUpper := ![(129/656 : ℚ), (177/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41324658337/1250000000000 : ℚ),(330597266697/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1168710485813/10000000000000 : ℚ),(584355242907/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7425167/19531250000 : ℚ),(760337101/2000000000000 : ℚ)⟩, ⟨(49658915123/10000000000000 : ℚ),(12414728781/2500000000000 : ℚ)⟩, ⟨(7091329334341/10000000000000 : ℚ),(3545664667171/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15483240671/1250000000000 : ℚ),(123865925369/10000000000000 : ℚ)⟩, ⟨(240481481913/10000000000000 : ℚ),(120240740957/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-869034275681/16000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (24138442106229/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7259901779681/1870000000000000 : ℚ), (-2453332686594661/135490000000000000 : ℚ), (-6895495811/4687500000 : ℚ)]
            pairSlope := ![(4547158820331/58437500000000 : ℚ), (85363109181383/529257812500000 : ℚ), (11582995811/4687500000 : ℚ)]
            pairLower := ![(71/1312 : ℚ), (97/692 : ℚ), (1127/1280 : ℚ)]
            pairUpper := ![(129/656 : ℚ), (177/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31036938417/1000000000000 : ℚ),(310369384171/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1097201913919/10000000000000 : ℚ),(3428755981/31250000000 : ℚ)⟩]
            lowerPowers := ![⟨(3285809739/10000000000000 : ℚ),(164290487/500000000000 : ℚ)⟩, ⟨(22506113971/5000000000000 : ℚ),(45012227943/10000000000000 : ℚ)⟩, ⟨(3523168034097/5000000000000 : ℚ),(1409267213639/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(11419212243/1000000000000 : ℚ),(114192122431/10000000000000 : ℚ)⟩, ⟨(112220364293/5000000000000 : ℚ),(224440728587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-19830887315413/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (90228696274197/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-18983189860023/897500000000000 : ℚ), (-389805002061603/8207500000000000 : ℚ), (-1587133827641/1089843750000 : ℚ)]
            pairSlope := ![(527448766337/2804687500000 : ℚ), (301367518372041/1025937500000000 : ℚ), (2676977577641/1089843750000 : ℚ)]
            pairLower := ![(361/2624 : ℚ), (299/1384 : ℚ), (2281/2560 : ℚ)]
            pairUpper := ![(45/164 : ℚ), (57/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145815347907/2500000000000 : ℚ),(583261391629/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(334180356571/2000000000000 : ℚ),(208862722857/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(47213598471/10000000000000 : ℚ),(5901699809/1250000000000 : ℚ)⟩, ⟨(159677882639/10000000000000 : ℚ),(1995973533/125000000000 : ℚ)⟩, ⟨(3661511211179/5000000000000 : ℚ),(7323022422359/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(304505679611/10000000000000 : ℚ),(76126419903/2500000000000 : ℚ)⟩, ⟨(476406751133/10000000000000 : ℚ),(238203375567/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-1549411861667/16000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (34875401701899/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-72259480574153/3590000000000000 : ℚ), (-1503579815988881/32830000000000000 : ℚ), (-181029285027/121093750000 : ℚ)]
            pairSlope := ![(9950028292613/56093750000000 : ℚ), (575453330207151/2051875000000000 : ℚ), (302123035027/121093750000 : ℚ)]
            pairLower := ![(361/2624 : ℚ), (299/1384 : ℚ), (2281/2560 : ℚ)]
            pairUpper := ![(45/164 : ℚ), (57/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110672275833/2000000000000 : ℚ),(276680689583/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6192365359/39062500000 : ℚ),(317049106381/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(42755724579/10000000000000 : ℚ),(2137786229/500000000000 : ℚ)⟩, ⟨(73950569757/5000000000000 : ℚ),(29580227903/2000000000000 : ℚ)⟩, ⟨(1820223171189/2500000000000 : ℚ),(7280892684757/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8919979421/312500000000 : ℚ),(285439341473/10000000000000 : ℚ)⟩, ⟨(450293851131/10000000000000 : ℚ),(112573462783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (1/32 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-9221832606649/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (2228625710001/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-374263293690919/102150000000000000 : ℚ), (-614782225558757/44390000000000000 : ℚ), (-12303393839601/8632812500000 : ℚ)]
            pairSlope := ![(62079281020393/798046875000000 : ℚ), (49322251507991/346796875000000 : ℚ), (20936206339601/8632812500000 : ℚ)]
            pairLower := ![(23/448 : ℚ), (7/58 : ℚ), (1571/1792 : ℚ)]
            pairUpper := ![(251/1336 : ℚ), (323/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135615185391/5000000000000 : ℚ),(271230370783/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1031771162037/10000000000000 : ℚ),(515885581019/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(824431407/2500000000000 : ℚ),(3297725629/10000000000000 : ℚ)⟩, ⟨(8287988391/2500000000000 : ℚ),(6630390713/2000000000000 : ℚ)⟩, ⟨(876139172507/1250000000000 : ℚ),(7009113380057/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(54753465911/5000000000000 : ℚ),(109506931823/10000000000000 : ℚ)⟩, ⟨(187767162053/10000000000000 : ℚ),(93883581027/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-3551845774887/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (21232142125117/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-57820855488049/17025000000000000 : ℚ), (-580268754866849/44390000000000000 : ℚ), (-101001779343/69062500000 : ℚ)]
            pairSlope := ![(4767655785179/66503906250000 : ℚ), (46132374118193/346796875000000 : ℚ), (170064279343/69062500000 : ℚ)]
            pairLower := ![(23/448 : ℚ), (7/58 : ℚ), (1571/1792 : ℚ)]
            pairUpper := ![(251/1336 : ℚ), (323/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(253703269633/10000000000000 : ℚ),(126851634817/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(965097369323/10000000000000 : ℚ),(241274342331/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2842739149/10000000000000 : ℚ),(56854783/200000000000 : ℚ)⟩, ⟨(3728229519/1250000000000 : ℚ),(29825836153/10000000000000 : ℚ)⟩, ⟨(3481568934437/5000000000000 : ℚ),(55705102951/80000000000 : ℚ)⟩]
            upperPowers := ![⟨(100724466133/10000000000000 : ℚ),(50362233067/5000000000000 : ℚ)⟩, ⟨(174441428999/10000000000000 : ℚ),(174441429/10000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-17168506319847/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (82399352978889/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-432743195442989/21850000000000000 : ℚ), (-104898168276753/2697500000000000 : ℚ), (-1425425673583/983886718750 : ℚ)]
            pairSlope := ![(7677717206677/42675781250000 : ℚ), (43835342753873/168593750000000 : ℚ), (2409312392333/983886718750 : ℚ)]
            pairLower := ![(121/896 : ℚ), (23/116 : ℚ), (3181/3584 : ℚ)]
            pairUpper := ![(89/334 : ℚ), (107/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(504956068229/10000000000000 : ℚ),(50495606823/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1525913944053/10000000000000 : ℚ),(762956972027/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4490439751/1000000000000 : ℚ),(44904397511/10000000000000 : ℚ)⟩, ⟨(40530183/3200000000 : ℚ),(31664205469/2500000000000 : ℚ)⟩, ⟨(7246500123047/10000000000000 : ℚ),(905812515381/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(140671967549/5000000000000 : ℚ),(281343935099/10000000000000 : ℚ)⟩, ⟨(401486557009/10000000000000 : ℚ),(40148655701/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-6689101855013/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (6352854311507/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3701474715461309/196650000000000000 : ℚ), (-403166671381077/10790000000000000 : ℚ), (-11705041719541/7871093750000 : ℚ)]
            pairSlope := ![(32544221880541/192041015625000 : ℚ), (10425975975811/42148437500000 : ℚ), (19576135469541/7871093750000 : ℚ)]
            pairLower := ![(121/896 : ℚ), (23/116 : ℚ), (3181/3584 : ℚ)]
            pairUpper := ![(89/334 : ℚ), (107/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238896494821/5000000000000 : ℚ),(477792989643/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(721915262671/5000000000000 : ℚ),(1443830525343/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(20313405877/5000000000000 : ℚ),(8125362351/2000000000000 : ℚ)⟩, ⟨(29203310587/2500000000000 : ℚ),(116813242349/10000000000000 : ℚ)⟩, ⟨(1800852304659/2500000000000 : ℚ),(7203409218637/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(131670880233/5000000000000 : ℚ),(263341760467/10000000000000 : ℚ)⟩, ⟨(756559449/20000000000 : ℚ),(378279724501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 0 (29/32 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-10770186236341/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (61435294749243/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2076881230449/865000000000000 : ℚ), (-234104757491/10500000000000 : ℚ), (-426998901215491/435000000000000 : ℚ)]
          pairSlope := ![(5640684487439/54062500000000 : ℚ), (1361868443923/6562500000000 : ℚ), (3276603186041/1699218750000 : ℚ)]
          pairLower := ![(125/5344 : ℚ), (1/8 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(1/4 : ℚ), (53/172 : ℚ), (463/512 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15838509171/500000000000 : ℚ),(316770183421/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71105665219/625000000000 : ℚ),(227538128701/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(197418399/5000000000000 : ℚ),(394836799/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(416502911163/10000000000000 : ℚ),(104125727791/2500000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-4160143747071/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (23479177157491/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-27184162561261/12110000000000000 : ℚ), (-13404049865683/630000000000000 : ℚ), (-145072565255103/145000000000000 : ℚ)]
          pairSlope := ![(36847485633349/378437500000000 : ℚ), (7736721693803/39375000000000 : ℚ), (1101640085671/566406250000 : ℚ)]
          pairLower := ![(125/5344 : ℚ), (1/8 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(1/4 : ℚ), (53/172 : ℚ), (463/512 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(297153124789/10000000000000 : ℚ),(29715312479/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53361766267/500000000000 : ℚ),(1067235325341/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(327242573/10000000000000 : ℚ),(163621287/5000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(196347518431/5000000000000 : ℚ),(392695036863/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-9118372746269/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (55321255421487/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5387105064857/3020000000000000 : ℚ), (-119524763771689/6748750000000000 : ℚ), (-261482781882849/267500000000000 : ℚ)]
          pairSlope := ![(1817578756633/18875000000000 : ℚ), (38796675163101/210898437500000 : ℚ), (3214540049301/1671875000000 : ℚ)]
          pairLower := ![(3/160 : ℚ), (19/172 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(131/544 : ℚ), (101/346 : ℚ), (577/640 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16761714607/625000000000 : ℚ),(268187433713/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102446769299/1000000000000 : ℚ),(1024467692991/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(21732187/1000000000000 : ℚ),(217321871/10000000000000 : ℚ)⟩, ⟨(26104051399/10000000000000 : ℚ),(130520257/50000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6689066149/312500000000 : ℚ),(214050116769/10000000000000 : ℚ)⟩, ⟨(575814007/16000000000 : ℚ),(44985469297/1250000000000 : ℚ)⟩, ⟨(3779712527641/5000000000000 : ℚ),(7559425055283/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-702252774543/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (21077444576111/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2009953786999/1208000000000000 : ℚ), (-909215607086423/53990000000000000 : ℚ), (-106597275838307/107000000000000 : ℚ)]
          pairSlope := ![(677157568397/7550000000000 : ℚ), (1171695001583107/6748750000000000 : ℚ), (1621014855291/835937500000 : ℚ)]
          pairLower := ![(3/160 : ℚ), (19/172 : ℚ), (47/64 : ℚ)]
          pairUpper := ![(131/544 : ℚ), (101/346 : ℚ), (577/640 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50160912467/2000000000000 : ℚ),(7837642573/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19161313251/200000000000 : ℚ),(958065662551/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(178136739/10000000000000 : ℚ),(8906837/500000000000 : ℚ)⟩, ⟨(584533199/250000000000 : ℚ),(23381327961/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(49835531861/2500000000000 : ℚ),(39868425489/2000000000000 : ℚ)⟩, ⟨(169197721593/5000000000000 : ℚ),(338395443187/10000000000000 : ℚ)⟩, ⟨(7520358734791/10000000000000 : ℚ),(940044841849/1250000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (29/32 : ℚ)
      (.split 2 (1/32 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-11003536670619/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (62270050811211/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1640395171313/268328000000000 : ℚ), (-1117091791919/75000000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
            pairSlope := ![(107004707660319/1048156250000000 : ℚ), (1390441301159/9375000000000 : ℚ), (399224181153/166015625000 : ℚ)]
            pairLower := ![(709/10688 : ℚ), (1/8 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(145/672 : ℚ), (161/688 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(323633431487/10000000000000 : ℚ),(5056772367/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(144143636137/1250000000000 : ℚ),(1153149089097/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3293778857/5000000000000 : ℚ),(1317511543/2000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(159146308299/10000000000000 : ℚ),(1591463083/100000000000 : ℚ)⟩, ⟨(24765727787/1250000000000 : ℚ),(198125822297/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-170078650393/3200000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (23807650422457/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1916068757385727/335410000000000000 : ℚ), (-10556884150079/750000000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
            pairSlope := ![(124189673653647/1310195312500000 : ℚ), (6510223933327/46875000000000 : ℚ), (810528835241/332031250000 : ℚ)]
            pairLower := ![(709/10688 : ℚ), (1/8 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(145/672 : ℚ), (161/688 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3037118757/100000000000 : ℚ),(303711875701/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1082165928293/10000000000000 : ℚ),(541082964147/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(359494243/625000000000 : ℚ),(5751907889/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(36849916993/2500000000000 : ℚ),(147399667973/10000000000000 : ℚ)⟩, ⟨(184248072809/10000000000000 : ℚ),(18424807281/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-19523080145509/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (17868870197829/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-145927760569203/5729375000000000 : ℚ), (-17989854615349/442500000000000 : ℚ), (-86582995451/60546875000 : ℚ)]
            pairSlope := ![(30142255286709/143234375000000 : ℚ), (7387097465459/27656250000000 : ℚ), (147129870451/60546875000 : ℚ)]
            pairLower := ![(3179/21376 : ℚ), (55/272 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(7/24 : ℚ), (53/172 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143552059893/2500000000000 : ℚ),(574208239573/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1654525018317/10000000000000 : ℚ),(827262509159/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(233046737/40000000000 : ℚ),(58261684251/10000000000000 : ℚ)⟩, ⟨(133549793471/10000000000000 : ℚ),(2086715523/156250000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(71816519059/2000000000000 : ℚ),(11221331103/312500000000 : ℚ)⟩, ⟨(416502911163/10000000000000 : ℚ),(104125727791/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-7624603425009/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (34523579917057/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2229274676291741/91670000000000000 : ℚ), (-484381427766827/12390000000000000 : ℚ), (-888530339567/605468750000 : ℚ)]
            pairSlope := ![(142615506880881/716171875000000 : ℚ), (196934032419451/774375000000000 : ℚ), (1493999089567/605468750000 : ℚ)]
            pairLower := ![(3179/21376 : ℚ), (55/272 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(7/24 : ℚ), (53/172 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(136153632589/2500000000000 : ℚ),(544614530357/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1569253632593/10000000000000 : ℚ),(784626816297/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(52966495567/10000000000000 : ℚ),(3310405973/625000000000 : ℚ)⟩, ⟨(123291435741/10000000000000 : ℚ),(61645717871/5000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(84407046487/2500000000000 : ℚ),(337628185949/10000000000000 : ℚ)⟩, ⟨(196347518431/5000000000000 : ℚ),(392695036863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (1/32 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-9072295679947/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (55145077364061/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3147062561913/647500000000000 : ℚ), (-17852565290639/1570750000000000 : ℚ), (-233208556153/166015625000 : ℚ)]
            pairSlope := ![(729109086243/8093750000000 : ℚ), (24841393264859/196343750000000 : ℚ), (399224181153/166015625000 : ℚ)]
            pairLower := ![(19/320 : ℚ), (19/172 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(55/272 : ℚ), (299/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(266832225879/10000000000000 : ℚ),(6670805647/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1021205136371/10000000000000 : ℚ),(255301284093/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2441742067/5000000000000 : ℚ),(976696827/2000000000000 : ℚ)⟩, ⟨(26104051399/10000000000000 : ℚ),(130520257/50000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(133549793471/10000000000000 : ℚ),(2086715523/156250000000 : ℚ)⟩, ⟨(159677882639/10000000000000 : ℚ),(1995973533/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-3493192983557/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (21008349593407/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17579330029133/3885000000000000 : ℚ), (-671688357577033/62830000000000000 : ℚ), (-478497585241/332031250000 : ℚ)]
            pairSlope := ![(1011933543503/12140625000000 : ℚ), (463151439075103/3926875000000000 : ℚ), (810528835241/332031250000 : ℚ)]
            pairLower := ![(19/320 : ℚ), (19/172 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(55/272 : ℚ), (299/1384 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124756892269/5000000000000 : ℚ),(249513784539/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(477462490759/5000000000000 : ℚ),(954924981519/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4240430623/10000000000000 : ℚ),(132513457/312500000000 : ℚ)⟩, ⟨(584533199/250000000000 : ℚ),(23381327961/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(123291435741/10000000000000 : ℚ),(61645717871/5000000000000 : ℚ)⟩, ⟨(73950569757/5000000000000 : ℚ),(29580227903/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-16967478293643/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (81790547151699/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-337910144913991/14910000000000000 : ℚ), (-528722129480151/15317500000000000 : ℚ), (-86582995451/60546875000 : ℚ)]
            pairSlope := ![(227797875289/1164843750000 : ℚ), (1849856575767197/7658750000000000 : ℚ), (147129870451/60546875000 : ℚ)]
            pairLower := ![(1549/10880 : ℚ), (65/344 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(19/68 : ℚ), (101/346 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(499043479223/10000000000000 : ℚ),(62380434903/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(378659940517/2500000000000 : ℚ),(1514639762069/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(25894695879/5000000000000 : ℚ),(51789391759/10000000000000 : ℚ)⟩, ⟨(27803423613/2500000000000 : ℚ),(111213694453/10000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(159893446049/5000000000000 : ℚ),(319786892099/10000000000000 : ℚ)⟩, ⟨(575814007/16000000000 : ℚ),(44985469297/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-6609336635381/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (31522705604841/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-321936410279291/14910000000000000 : ℚ), (-2027690351036623/61270000000000000 : ℚ), (-888530339567/605468750000 : ℚ)]
            pairSlope := ![(4301948408563/23296875000000 : ℚ), (1756138086731939/7658750000000000 : ℚ), (1493999089567/605468750000 : ℚ)]
            pairLower := ![(1549/10880 : ℚ), (65/344 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(19/68 : ℚ), (101/346 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(236047736977/5000000000000 : ℚ),(94419094791/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(286570050953/2000000000000 : ℚ),(716425127383/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(46979883619/10000000000000 : ℚ),(2348994181/500000000000 : ℚ)⟩, ⟨(20464729537/2000000000000 : ℚ),(51161823843/5000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(150017836179/5000000000000 : ℚ),(300035672359/10000000000000 : ℚ)⟩, ⟨(169197721593/5000000000000 : ℚ),(338395443187/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell11Data) reserveBounds (by decide +kernel)

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![15/16,1/2,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![7/8,0,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![15/16,1/2,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![7/8,0,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![15/16,1/2,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart042
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1/2,1/8,0] : Fin 4 → ℝ) i) ((![5/8,1,1/2,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![7/8,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![15/16,1/2,1/8,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart037.checkedPacket, HlawkaHalfFarEta12CoverPart042.checkedPacket⟩

#print axioms solution
