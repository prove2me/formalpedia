-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_004_region_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:34:14.495274+00:00
-- url     : https://prove2.me/submissions/1b2276fe-23b4-4c06-9f25-cad33221da17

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
open Set HlawkaDualHalfFar HlawkaDualHalfFarRational

namespace HlawkaDualHalfClosedTree

def CoveredRange (p₀ p₁ e c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ p ∈ Icc p₀ p₁, ∀ u : Fin 4 → ℝ, (∀ i, u i ∈ Icc (lo i) (hi i)) → 0≤cubeGap p e c u

theorem covered_closed_range {p₀ p₁ e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hp₀ : (27/10:ℝ)≤p₀) (hp₁ : p₀<p₁)
    (hc : c ∈ Icc 0 1) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c p₀ ((p₁-p₀)^2/50) lo hi)
    (hU : EndpointSupport e c p₁ ((p₁-p₀)^2/50) lo hi) : CoveredRange p₀ p₁ e c lo hi := by
  intro p hp u hu
  let t i := if lo i<hi i then (u i-lo i)/(hi i-lo i) else 0
  have ht (i : Fin 4) : t i ∈ Icc 0 1 := by
    by_cases hWidth : lo i<hi i
    · simpa only [t,if_pos hWidth] using
        (show (u i-lo i)/(hi i-lo i) ∈ Icc (0:ℝ) 1 from
          ⟨div_nonneg (sub_nonneg.mpr (hu i).1) (sub_nonneg.mpr hWidth.le),
            (div_le_one (sub_pos.mpr hWidth)).2 (sub_le_sub_right (hu i).2 _)⟩)
    · simp [t,hWidth,Set.mem_Icc]
  have same : mixedCoordinate lo hi t=u := by
    funext i
    by_cases hWidth : lo i<hi i
    · simp only [mixedCoordinate,t,if_pos hWidth]
      field_simp [ne_of_gt (sub_pos.mpr hWidth)]
      <;> ring
    · have eq : u i=lo i := ((hu i).2.trans (le_of_not_gt hWidth)).antisymm (hu i).1
      simp [mixedCoordinate,t,hWidth,eq]
  have gate := supported_cube hp₀ hp₁ hp hc ht h hL hU
  rwa [same] at gate

theorem covered_closed_box {e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hc : c ∈ Icc 0 1) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c (27/10) (1/20000) lo hi)
    (hU : EndpointSupport e c (11/4) (1/20000) lo hi) : CoveredBox e c lo hi := by
  exact covered_closed_range (le_refl (27/10:ℝ)) (by norm_num : (27/10:ℝ)<11/4) hc h
    (by norm_num; exact hL) (by norm_num; exact hU)

def check (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Bool
  | .cell lower upper => decide (RationalCube e lo hi) &&
    decide (lower.valid 27 10 e c (1/20000) lo hi) && decide (upper.valid 11 4 e c (1/20000) lo hi)
  | .split axis midpoint lower upper =>
    check e c lo (Function.update hi axis midpoint) lower && check e c (Function.update lo axis midpoint) hi upper

theorem sound_checked {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Icc 0 1) (h : check e c lo hi tree=true) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] at h
    obtain ⟨norm,checkLow,checkHigh⟩ := h
    have low := EndpointData.sound (by decide : 0<10) (by decide : 10≤27) checkLow
    have high := EndpointData.sound (by decide : 0<4) (by decide : 4≤11) checkHigh
    have error : (((1/20000:ℚ):ℝ))=(1/20000:ℝ) := by norm_num
    rw [error] at low high
    exact covered_closed_box hc (normalized_of_rational norm) low high
  | split axis midpoint lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := Bool.and_eq_true_iff.mp h
    exact covered_rational_split axis (ihL hL) (ihU hU)


end HlawkaDualHalfClosedTree
end

section
namespace HlawkaHalfEta19FacesThirdPart001
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (19/100 : ℚ)
private def reserve : ℚ := (37/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 0 (1/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-119811505911/8000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (27446024427021/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(33197700152337/625000000000000 : ℚ), (173661259055769/12730000000000000 : ℚ), (-29429533550928631/179810000000000000 : ℚ)]
          pairSlope := ![(-1467260698653/39062500000000 : ℚ), (-583457322591/39781250000000 : ℚ), (83569079775386187/106762187500000000 : ℚ)]
          pairLower := ![(-119/324 : ℚ), (-43/195 : ℚ), (19/81 : ℚ)]
          pairUpper := ![(133/432 : ℚ), (3/16 : ℚ), (6327/8992 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88096695521/10000000000000 : ℚ),(44048347761/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(508259711611/10000000000000 : ℚ),(127064927903/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(669121936769/10000000000000 : ℚ),(66912193677/1000000000000 : ℚ)⟩, ⟨(5273772619/312500000000 : ℚ),(168760723809/10000000000000 : ℚ)⟩, ⟨(49850002023/2500000000000 : ℚ),(199400008093/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(415521322187/10000000000000 : ℚ),(103880330547/2500000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(3870990877359/10000000000000 : ℚ),(48387385967/125000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-225975495037/16000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (10243587067483/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(31458035161281/625000000000000 : ℚ), (160456948103207/12730000000000000 : ℚ), (-1824953171277193/11238125000000000 : ℚ)]
          pairSlope := ![(-4954860754749/136718750000000 : ℚ), (-2195726113269/159125000000000 : ℚ), (82351478697200217/106762187500000000 : ℚ)]
          pairLower := ![(-119/324 : ℚ), (-43/195 : ℚ), (19/81 : ℚ)]
          pairUpper := ![(133/432 : ℚ), (3/16 : ℚ), (6327/8992 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4035276697/500000000000 : ℚ),(80705533941/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58202199247/1250000000000 : ℚ),(465617593977/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(636436920633/10000000000000 : ℚ),(318218460317/5000000000000 : ℚ)⟩, ⟨(78237159767/5000000000000 : ℚ),(31294863907/2000000000000 : ℚ)⟩, ⟨(37091004611/2000000000000 : ℚ),(11590938941/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(391752438917/10000000000000 : ℚ),(195876219459/5000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(59430481743/156250000000 : ℚ),(3803550831553/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-22677152331/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (3493185581871/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(436581076714269/11165000000000000 : ℚ), (76322057829163/52790000000000000 : ℚ), (-2581474007034593/12756500000000000 : ℚ)]
          pairSlope := ![(-40051088911287/174453125000000 : ℚ), (-228580798463409/1319750000000000 : ℚ), (25949351658087767/30296687500000000 : ℚ)]
          pairLower := ![(-1/2 : ℚ), (-43/119 : ℚ), (76/281 : ℚ)]
          pairUpper := ![(505/3456 : ℚ), (1/120 : ℚ), (2755/3808 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3334875341/10000000000000 : ℚ),(1667437671/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32344310943/5000000000000 : ℚ),(64688621887/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩, ⟨(292879945739/10000000000000 : ℚ),(14643997287/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(555568533/100000000000 : ℚ),(55556853301/10000000000000 : ℚ)⟩, ⟨(24333839/10000000000000 : ℚ),(304173/125000000000 : ℚ)⟩, ⟨(521622846063/1250000000000 : ℚ),(834596553701/2000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-40255036581/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (1227052558171/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(418943573484757/11165000000000000 : ℚ), (36257127800509/26395000000000000 : ℚ), (-51364296391656099/255130000000000000 : ℚ)]
          pairSlope := ![(-38773237699737/174453125000000 : ℚ), (-21723943041633/131975000000000 : ℚ), (16015800077945031/18935429687500000 : ℚ)]
          pairLower := ![(-1/2 : ℚ), (-43/119 : ℚ), (76/281 : ℚ)]
          pairUpper := ![(505/3456 : ℚ), (1/120 : ℚ), (2755/3808 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1437679877/5000000000000 : ℚ),(575071951/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1394377907/250000000000 : ℚ),(55775116281/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩, ⟨(68585926181/2500000000000 : ℚ),(10973748189/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(25231526511/5000000000000 : ℚ),(50463053023/10000000000000 : ℚ)⟩, ⟨(19153651/10000000000000 : ℚ),(4788413/2500000000000 : ℚ)⟩, ⟨(1026497351639/2500000000000 : ℚ),(4105989406557/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (1/4 : ℚ)
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-23392936664157/200000000000000 : ℚ), (-17/10 : ℚ), (-12416113884413/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (100118871964377/200000000000000 : ℚ), (27/10 : ℚ), (67190122061667/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(380206439834803/23790000000000000 : ℚ), (-706662383739/440000000000000 : ℚ), (-135699243812894097/509742500000000000 : ℚ)]
            pairSlope := ![(14904692804637/123906250000000 : ℚ), (2123199218097/11000000000000 : ℚ), (14264594791407981/15929453125000000 : ℚ)]
            pairLower := ![(-575/5184 : ℚ), (1/120 : ℚ), (245/648 : ℚ)]
            pairUpper := ![(451/1296 : ℚ), (3/8 : ℚ), (5917/8992 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(43001721809/625000000000 : ℚ),(137605509789/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11411869379/312500000000 : ℚ),(365179820129/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(74162127381/400000000000 : ℚ),(927026592263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62213075983/500000000000 : ℚ),(1244261519661/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26394151181/10000000000000 : ℚ),(13197075591/5000000000000 : ℚ)⟩, ⟨(24333839/10000000000000 : ℚ),(304173/125000000000 : ℚ)⟩, ⟨(144719118191/2000000000000 : ℚ),(180898897739/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(144604952653/2500000000000 : ℚ),(578419810613/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(3230444111039/10000000000000 : ℚ),(10095137847/31250000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-1833319008071/16000000000000 : ℚ), (-7/4 : ℚ), (-4808554703369/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (38816739298601/80000000000000 : ℚ), (11/4 : ℚ), (25746257354653/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(358150292555881/23790000000000000 : ℚ), (-16825584773/11000000000000 : ℚ), (-270418653070598461/1019485000000000000 : ℚ)]
            pairSlope := ![(2835201332493/24781250000000 : ℚ), (252699806853/1375000000000 : ℚ), (450540441439047/509742500000000 : ℚ)]
            pairLower := ![(-575/5184 : ℚ), (1/120 : ℚ), (245/648 : ℚ)]
            pairUpper := ![(451/1296 : ℚ), (3/8 : ℚ), (5917/8992 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(130951357719/2000000000000 : ℚ),(163689197149/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42933524137/1250000000000 : ℚ),(343468193097/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(352879448169/2000000000000 : ℚ),(882198620423/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1170284425211/10000000000000 : ℚ),(292571106303/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(23646008563/10000000000000 : ℚ),(5911502141/2500000000000 : ℚ)⟩, ⟨(19153651/10000000000000 : ℚ),(4788413/2500000000000 : ℚ)⟩, ⟨(689247922673/10000000000000 : ℚ),(344623961337/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(274341646179/5000000000000 : ℚ),(548683292359/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(790887122137/2500000000000 : ℚ),(3163548488549/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-67939542004739/200000000000000 : ℚ), (-17/10 : ℚ), (-5546654511041/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (195910769435283/200000000000000 : ℚ), (27/10 : ℚ), (111443793658749/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-466966953722027/93310000000000000 : ℚ), (-706662383739/440000000000000 : ℚ), (-9387999284555781/18091562500000000 : ℚ)]
            pairSlope := ![(5200386603183/18224609375000 : ℚ), (2123199218097/11000000000000 : ℚ), (23813485844713659/18091562500000000 : ℚ)]
            pairLower := ![(365/20736 : ℚ), (1/120 : ℚ), (461/864 : ℚ)]
            pairUpper := ![(101/216 : ℚ), (3/8 : ℚ), (3471/4496 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1998221823667/10000000000000 : ℚ),(499555455917/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203921121729/2500000000000 : ℚ),(815684486917/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(906994302941/2500000000000 : ℚ),(725595442353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2063773956643/10000000000000 : ℚ),(515943489161/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(91622741/5000000000000 : ℚ),(183245483/10000000000000 : ℚ)⟩, ⟨(24333839/10000000000000 : ℚ),(304173/125000000000 : ℚ)⟩, ⟨(229253200233/1250000000000 : ℚ),(366805120373/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(642114660171/5000000000000 : ℚ),(1284229320343/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(4972747869521/10000000000000 : ℚ),(2486373934761/5000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-27153179517713/80000000000000 : ℚ), (-7/4 : ℚ), (-10901675287913/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (77470469626979/80000000000000 : ℚ), (11/4 : ℚ), (43343882686753/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-64258610525939/13330000000000000 : ℚ), (-16825584773/11000000000000 : ℚ), (-302765021376590193/578930000000000000 : ℚ)]
            pairSlope := ![(14304422892933/52070312500000 : ℚ), (252699806853/1375000000000 : ℚ), (23758781827548951/18091562500000000 : ℚ)]
            pairLower := ![(365/20736 : ℚ), (1/120 : ℚ), (461/864 : ℚ)]
            pairUpper := ![(101/216 : ℚ), (3/8 : ℚ), (3471/4496 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(484878205673/2500000000000 : ℚ),(1939512822693/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97336386499/1250000000000 : ℚ),(778691091993/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(880346245761/2500000000000 : ℚ),(704276996609/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1970176485761/10000000000000 : ℚ),(985088242881/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(149730981/10000000000000 : ℚ),(74865491/5000000000000 : ℚ)⟩, ⟨(19153651/10000000000000 : ℚ),(4788413/2500000000000 : ℚ)⟩, ⟨(1777316419199/10000000000000 : ℚ),(555411381/3125000000 : ℚ)⟩]
            upperPowers := ![⟨(154541803179/1250000000000 : ℚ),(1236334425433/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1227207114143/2500000000000 : ℚ),(4908828456573/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-866551015127/40000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (34627823585739/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(38563595181547/2001875000000000 : ℚ), (243394191421413/84967000000000000 : ℚ), (-1328408112725848191/3725185000000000000 : ℚ)]
            pairSlope := ![(786294508599/62558593750000 : ℚ), (52443571039041/10620875000000000 : ℚ), (3975415694065501/3637875976562500 : ℚ)]
            pairLower := ![(-7/32 : ℚ), (-101/952 : ℚ), (1831/4496 : ℚ)]
            pairUpper := ![(1691/6912 : ℚ), (383/3120 : ℚ), (5753/7616 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127433972811/10000000000000 : ℚ),(31858493203/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80156999041/1250000000000 : ℚ),(641255992329/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(23407118219/10000000000000 : ℚ),(1170355911/500000000000 : ℚ)⟩, ⟨(884356786057/10000000000000 : ℚ),(442178393029/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(223386884361/10000000000000 : ℚ),(111693442181/5000000000000 : ℚ)⟩, ⟨(1735358831/500000000000 : ℚ),(34707176621/10000000000000 : ℚ)⟩, ⟨(937739219349/2000000000000 : ℚ),(2344348048373/5000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-1645606323883/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (2602536339183/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(573623010416929/32030000000000000 : ℚ), (546155993172939/212417500000000000 : ℚ), (-2662691195805387577/7450370000000000000 : ℚ)]
            pairSlope := ![(1488874189149/125117187500000 : ℚ), (4793294131899/1062087500000000 : ℚ), (63164190908981379/58206015625000000 : ℚ)]
            pairLower := ![(-7/32 : ℚ), (-101/952 : ℚ), (1831/4496 : ℚ)]
            pairUpper := ![(1691/6912 : ℚ), (383/3120 : ℚ), (5753/7616 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117543308847/10000000000000 : ℚ),(7346456803/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36967845727/625000000000 : ℚ),(591485531633/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(20923395767/10000000000000 : ℚ),(2615424471/1250000000000 : ℚ)⟩, ⟨(422756816757/5000000000000 : ℚ),(169102726703/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(208201888681/10000000000000 : ℚ),(104100944341/5000000000000 : ℚ)⟩, ⟨(31251545157/10000000000000 : ℚ),(15625772579/5000000000000 : ℚ)⟩, ⟨(1155847305609/2500000000000 : ℚ),(4623389222437/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-12802438532513/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (68498950739391/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2322137213231/208000000000000 : ℚ), (-322954218909791/160130000000000000 : ℚ), (-767733252448677701/1667375000000000000 : ℚ)]
            pairSlope := ![(2109030850359/16250000000000 : ℚ), (952032407262027/10008125000000000 : ℚ), (130344721723434631/104210937500000000 : ℚ)]
            pairLower := ![(-5/64 : ℚ), (41/1904 : ℚ), (4277/8992 : ℚ)]
            pairUpper := ![(593/1728 : ℚ), (37/156 : ℚ), (1499/1904 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188271154889/5000000000000 : ℚ),(376542309779/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(634249543883/5000000000000 : ℚ),(1268499087767/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(315802573/10000000000000 : ℚ),(157901287/5000000000000 : ℚ)⟩, ⟨(672409707733/5000000000000 : ℚ),(1344819415467/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(557031274233/10000000000000 : ℚ),(278515637117/5000000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(1048560890919/2000000000000 : ℚ),(1310701113649/2500000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-992197194749/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (5252535748537/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(383159610727/36400000000000 : ℚ), (-1204479720811/640520000000000 : ℚ), (-386267161002120471/833687500000000000 : ℚ)]
            pairSlope := ![(87582344391/710937500000 : ℚ), (886096787328207/10008125000000000 : ℚ), (129900954694364777/104210937500000000 : ℚ)]
            pairLower := ![(-5/64 : ℚ), (41/1904 : ℚ), (4277/8992 : ℚ)]
            pairUpper := ![(593/1728 : ℚ), (37/156 : ℚ), (1499/1904 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17717807049/500000000000 : ℚ),(354356140981/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1193758124667/10000000000000 : ℚ),(298439531167/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(26065827/1000000000000 : ℚ),(260658271/10000000000000 : ℚ)⟩, ⟨(647885294273/5000000000000 : ℚ),(1295770588547/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(66003222513/1250000000000 : ℚ),(105605156021/2000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(5180484685689/10000000000000 : ℚ),(518048468569/1000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 0 (1/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-110796263166251/200000000000000 : ℚ), (-17/10 : ℚ), (-22497271238453/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (266558917857561/200000000000000 : ℚ), (27/10 : ℚ), (97687869940971/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(33854253852637/2666000000000000 : ℚ), (173661259055769/12730000000000000 : ℚ), (-12939487841952809/17981000000000000 : ℚ)]
          pairSlope := ![(101231781488019/416562500000000 : ℚ), (-583457322591/39781250000000 : ℚ), (4512560366564883/2809531250000000 : ℚ)]
          pairLower := ![(-11/216 : ℚ), (-43/195 : ℚ), (50/81 : ℚ)]
          pairUpper := ![(1201/2592 : ℚ), (3/16 : ℚ), (15319/17984 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(651742724507/2000000000000 : ℚ),(407339202817/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165421112047/2500000000000 : ℚ),(661684448189/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(4936276256621/10000000000000 : ℚ),(2468138128311/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226129328567/1250000000000 : ℚ),(1809034628537/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(201657853/625000000000 : ℚ),(3226525649/10000000000000 : ℚ)⟩, ⟨(5273772619/312500000000 : ℚ),(168760723809/10000000000000 : ℚ)⟩, ⟨(2718375583709/10000000000000 : ℚ),(271837558371/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1253001605747/10000000000000 : ℚ),(313250401437/2500000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(3242642977583/5000000000000 : ℚ),(6485285955167/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-8809254671459/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (37846852130747/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(20311789118631/1666250000000000 : ℚ), (160456948103207/12730000000000000 : ℚ), (-124615658915450741/170819500000000000 : ℚ)]
          pairSlope := ![(24359561830521/104140625000000 : ℚ), (-2195726113269/159125000000000 : ℚ), (21508555084476219/13345273437500000 : ℚ)]
          pairLower := ![(-11/216 : ℚ), (-43/195 : ℚ), (50/81 : ℚ)]
          pairUpper := ![(1201/2592 : ℚ), (3/16 : ℚ), (15319/17984 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(629232476531/10000000000000 : ℚ),(157308119133/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215038932561/1250000000000 : ℚ),(1720311460489/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2780238599/10000000000000 : ℚ),(13901193/50000000000 : ℚ)⟩, ⟨(78237159767/5000000000000 : ℚ),(31294863907/2000000000000 : ℚ)⟩, ⟨(2653589316419/10000000000000 : ℚ),(132679465821/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1205721563563/10000000000000 : ℚ),(301430390891/2500000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1286697129027/2000000000000 : ℚ),(402092852821/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-2026461825563/8000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (162860468170689/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-361077965271403/6630000000000000 : ℚ), (173661259055769/12730000000000000 : ℚ), (-198514509554689/155000000000000 : ℚ)]
          pairSlope := ![(73241784118161/138125000000000 : ℚ), (-583457322591/39781250000000 : ℚ), (353514509554689/155000000000000 : ℚ)]
          pairLower := ![(139/1296 : ℚ), (-43/195 : ℚ), (131/162 : ℚ)]
          pairUpper := ![(401/648 : ℚ), (3/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1490045459971/10000000000000 : ℚ),(372511364993/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3015934595753/10000000000000 : ℚ),(1507967297877/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24104962297/10000000000000 : ℚ),(12052481149/5000000000000 : ℚ)⟩, ⟨(5273772619/312500000000 : ℚ),(168760723809/10000000000000 : ℚ)⟩, ⟨(563562333883/1000000000000 : ℚ),(5635623338831/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(136838181667/500000000000 : ℚ),(2736763633341/10000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-805520181187/3200000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (64052115762569/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-88525012552441/1657500000000000 : ℚ), (160456948103207/12730000000000000 : ℚ), (-203336711816749/155000000000000 : ℚ)]
          pairSlope := ![(17889617867229/34531250000000 : ℚ), (-2195726113269/159125000000000 : ℚ), (358336711816749/155000000000000 : ℚ)]
          pairLower := ![(139/1296 : ℚ), (-43/195 : ℚ), (131/162 : ℚ)]
          pairUpper := ![(401/648 : ℚ), (3/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57537155799/400000000000 : ℚ),(5618862871/39062500000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2911459807389/10000000000000 : ℚ),(291145980739/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4311783459/2000000000000 : ℚ),(1347432331/625000000000 : ℚ)⟩, ⟨(78237159767/5000000000000 : ℚ),(31294863907/2000000000000 : ℚ)⟩, ⟨(557608997757/1000000000000 : ℚ),(5576089977571/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2671872675403/10000000000000 : ℚ),(667968168851/2500000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-51476761119947/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (32901125669163/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3260238349175597/45730000000000000 : ℚ), (-706662383739/440000000000000 : ℚ), (-1258969011535665849/1434610000000000000 : ℚ)]
          pairSlope := ![(93946629367989/178632812500000 : ℚ), (2123199218097/11000000000000 : ℚ), (647192943268893/358652500000000 : ℚ)]
          pairLower := ![(505/3456 : ℚ), (1/120 : ℚ), (893/1296 : ℚ)]
          pairUpper := ![(761/1296 : ℚ), (3/8 : ℚ), (7967/8992 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1514022385879/10000000000000 : ℚ),(37850559647/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1523200262461/5000000000000 : ℚ),(3046400524923/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(555568533/100000000000 : ℚ),(55556853301/10000000000000 : ℚ)⟩, ⟨(24333839/10000000000000 : ℚ),(304173/125000000000 : ℚ)⟩, ⟨(182909153227/500000000000 : ℚ),(3658183064541/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1187613357119/5000000000000 : ℚ),(2375226714239/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1442493938233/2000000000000 : ℚ),(3606234845583/5000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-20468103151661/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (64718277090907/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3196721125656551/45730000000000000 : ℚ), (-16825584773/11000000000000 : ℚ), (-20010734243676963/22415781250000000 : ℚ)]
          pairSlope := ![(91625934665871/178632812500000 : ℚ), (252699806853/1375000000000 : ℚ), (2545154565075549/1400986328125000 : ℚ)]
          pairLower := ![(505/3456 : ℚ), (1/120 : ℚ), (893/1296 : ℚ)]
          pairUpper := ![(761/1296 : ℚ), (3/8 : ℚ), (7967/8992 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(731003683987/5000000000000 : ℚ),(58480294719/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(367717483471/1250000000000 : ℚ),(2941739867769/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25231526511/5000000000000 : ℚ),(50463053023/10000000000000 : ℚ)⟩, ⟨(19153651/10000000000000 : ℚ),(4788413/2500000000000 : ℚ)⟩, ⟨(718137744563/2000000000000 : ℚ),(28052255647/78125000000 : ℚ)⟩]
          upperPowers := ![⟨(578207952551/2500000000000 : ℚ),(462566362041/2000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(7168956201503/10000000000000 : ℚ),(224029881297/312500000000 : ℚ)⟩] }
      )
      (.split 0 (1/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-99742974209333/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (49898231513577/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-20049386027798013/70045000000000000 : ℚ), (-7819496393109/400000000000000 : ℚ), (-6832257746533/5037500000000 : ℚ)]
            pairSlope := ![(262488806521893/273613281250000 : ℚ), (12043264218223/50000000000000 : ℚ), (11869757746533/5037500000000 : ℚ)]
            pairLower := ![(5101/13824 : ℚ), (241/2776 : ℚ), (2189/2592 : ℚ)]
            pairUpper := ![(229/324 : ℚ), (3/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(733404222127/2500000000000 : ℚ),(2933616888509/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4620206621627/10000000000000 : ℚ),(1155051655407/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(21174264673/312500000000 : ℚ),(677576469537/10000000000000 : ℚ)⟩, ⟨(6810570179/5000000000000 : ℚ),(13621140359/10000000000000 : ℚ)⟩, ⟨(3168247261337/5000000000000 : ℚ),(253459780907/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(3918179019189/10000000000000 : ℚ),(391817901919/1000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-40148426844159/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (99362195475587/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-40033152721125613/140090000000000000 : ℚ), (-37464448304417/2000000000000000 : ℚ), (-35024960447549/25187500000000 : ℚ)]
            pairSlope := ![(129849174791271/136806640625000 : ℚ), (57413836452139/250000000000000 : ℚ), (60212460447549/25187500000000 : ℚ)]
            pairLower := ![(5101/13824 : ℚ), (241/2776 : ℚ), (2189/2592 : ℚ)]
            pairUpper := ![(229/324 : ℚ), (3/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2867744774581/10000000000000 : ℚ),(1433872387291/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1129115857677/2500000000000 : ℚ),(4516463430709/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(161157085359/2500000000000 : ℚ),(644628341437/10000000000000 : ℚ)⟩, ⟨(12054337511/10000000000000 : ℚ),(1506792189/1250000000000 : ℚ)⟩, ⟨(3141590726927/5000000000000 : ℚ),(1256636290771/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1925390402709/5000000000000 : ℚ),(3850780805419/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-14383857113101/40000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (203060048708061/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-748774374303159/4525625000000000 : ℚ), (-131203742976139/120430000000000000 : ℚ), (-250923553455997/184031250000000 : ℚ)]
            pairSlope := ![(25229485148571/35356445312500 : ℚ), (394490386233777/3010750000000000 : ℚ), (434954803455997/184031250000000 : ℚ)]
            pairLower := ![(5695/20736 : ℚ), (1/120 : ℚ), (32831/38720 : ℚ)]
            pairUpper := ![(539/864 : ℚ), (413/1388 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1057636552433/5000000000000 : ℚ),(2115273104867/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3760371272371/10000000000000 : ℚ),(940092818093/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12210560527/400000000000 : ℚ),(38158001647/1250000000000 : ℚ)⟩, ⟨(24333839/10000000000000 : ℚ),(304173/125000000000 : ℚ)⟩, ⟨(3202666101421/5000000000000 : ℚ),(6405332202843/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2797065015503/10000000000000 : ℚ),(174816563469/625000000000 : ℚ)⟩, ⟨(23686102171/625000000000 : ℚ),(378977634737/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-28774068240159/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (80382256406397/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11856057114550047/72410000000000000 : ℚ), (-123534309023059/120430000000000000 : ℚ), (-17152714821551/12268750000000 : ℚ)]
            pairSlope := ![(3962006862651/5657031250000 : ℚ), (74258985872457/602150000000000 : ℚ), (29421464821551/12268750000000 : ℚ)]
            pairLower := ![(5695/20736 : ℚ), (1/120 : ℚ), (32831/38720 : ℚ)]
            pairUpper := ![(539/864 : ℚ), (413/1388 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2055290588581/10000000000000 : ℚ),(1027645294291/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3653738927563/10000000000000 : ℚ),(913434731891/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(143081686641/5000000000000 : ℚ),(286163373283/10000000000000 : ℚ)⟩, ⟨(19153651/10000000000000 : ℚ),(4788413/2500000000000 : ℚ)⟩, ⟨(3176355486267/5000000000000 : ℚ),(1270542194507/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(341480827729/1250000000000 : ℚ),(2731846621833/10000000000000 : ℚ)⟩, ⟨(22293159721/625000000000 : ℚ),(356690555537/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 0 (3/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-13417631563191/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (14110673988483/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(79692779599451/2870000000000000 : ℚ), (82513544658573/79565000000000000 : ℚ), (-959679844424577/1025000000000000 : ℚ)]
          pairSlope := ![(12967624718649/89687500000000 : ℚ), (-246959797381839/1989125000000000 : ℚ), (1984679844424577/1025000000000000 : ℚ)]
          pairLower := ![(-65/432 : ℚ), (-129/433 : ℚ), (357/562 : ℚ)]
          pairUpper := ![(1045/2592 : ℚ), (1/120 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78927244489/2000000000000 : ℚ),(197318111223/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(653271943911/5000000000000 : ℚ),(1306543887823/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(30062836221/5000000000000 : ℚ),(60125672443/10000000000000 : ℚ)⟩, ⟨(380254968761/10000000000000 : ℚ),(190127484381/5000000000000 : ℚ)⟩, ⟨(1468541202091/5000000000000 : ℚ),(2937082404183/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(860596334087/10000000000000 : ℚ),(107574541761/1250000000000 : ℚ)⟩, ⟨(24333839/10000000000000 : ℚ),(304173/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-5203896233967/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (27073869458537/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(75576618755121/2870000000000000 : ℚ), (155273725136331/159130000000000000 : ℚ), (-11929196773201/12500000000000 : ℚ)]
          pairSlope := ![(62182806171399/448437500000000 : ℚ), (-92981359843233/795650000000000 : ℚ), (24429196773201/12500000000000 : ℚ)]
          pairLower := ![(-65/432 : ℚ), (-129/433 : ℚ), (357/562 : ℚ)]
          pairUpper := ![(1045/2592 : ℚ), (1/120 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(371706873853/10000000000000 : ℚ),(185853436927/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1230630429933/10000000000000 : ℚ),(615315214967/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3418309991/625000000000 : ℚ),(54692959857/10000000000000 : ℚ)⟩, ⟨(178957536493/5000000000000 : ℚ),(357915072987/10000000000000 : ℚ)⟩, ⟨(2871195247677/10000000000000 : ℚ),(1435597623839/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(164476384987/2000000000000 : ℚ),(102797740617/1250000000000 : ℚ)⟩, ⟨(19153651/10000000000000 : ℚ),(4788413/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-5480857044309/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (40151383861293/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(84391738435937/2827000000000000 : ℚ), (-13822198437444231/1264610000000000000 : ℚ), (-1756968602830687/1835000000000000 : ℚ)]
          pairSlope := ![(10899809827749/441718750000000 : ℚ), (-4099101233797241/19759531250000000 : ℚ), (3591968602830687/1835000000000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (-43/119 : ℚ), (671/1038 : ℚ)]
          pairUpper := ![(1531/5184 : ℚ), (-189/3464 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40300419443/2500000000000 : ℚ),(161201677773/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(743544145579/10000000000000 : ℚ),(37177207279/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩, ⟨(1539529284363/5000000000000 : ℚ),(3079058568727/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(185698133473/5000000000000 : ℚ),(371396266947/10000000000000 : ℚ)⟩, ⟨(971687453/2500000000000 : ℚ),(3886749813/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-83629735757/3200000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (3030836961713/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(158232046219663/5654000000000000 : ℚ), (-6592965360010441/632305000000000000 : ℚ), (-358290149579651/367000000000000 : ℚ)]
          pairSlope := ![(2601181001457/110429687500000 : ℚ), (-15591355425751847/79038125000000000 : ℚ), (725290149579651/367000000000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (-43/119 : ℚ), (671/1038 : ℚ)]
          pairUpper := ![(1531/5184 : ℚ), (-189/3464 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2986776277/200000000000 : ℚ),(149338813851/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(688826582207/10000000000000 : ℚ),(10762915347/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩, ⟨(1506309491427/5000000000000 : ℚ),(602523796571/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(87356062977/2500000000000 : ℚ),(349424251909/10000000000000 : ℚ)⟩, ⟨(3360708019/10000000000000 : ℚ),(168035401/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.split 2 (-7/16 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-17100876447043/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (82194834628773/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(407637866142607/155090000000000000 : ℚ), (243394191421413/84967000000000000 : ℚ), (-414570163490609587/465648125000000000 : ℚ)]
            pairSlope := ![(3168575943444/18931884765625 : ℚ), (52443571039041/10620875000000000 : ℚ), (13208868178870623/7275751953125000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (-101/952 : ℚ), (6327/8992 : ℚ)]
            pairUpper := ![(14861/41472 : ℚ), (383/3120 : ℚ), (13369/15232 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(502966954323/10000000000000 : ℚ),(125741738581/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1522126567199/10000000000000 : ℚ),(1902658209/12500000000 : ℚ)⟩]
            lowerPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(23407118219/10000000000000 : ℚ),(1170355911/500000000000 : ℚ)⟩, ⟨(3870990877359/10000000000000 : ℚ),(48387385967/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(313012189929/5000000000000 : ℚ),(626024379859/10000000000000 : ℚ)⟩, ⟨(1735358831/500000000000 : ℚ),(34707176621/10000000000000 : ℚ)⟩, ⟨(1406220337803/2000000000000 : ℚ),(878887711127/1250000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-6662265289467/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (6336623111203/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(386976105524097/155090000000000000 : ℚ), (546155993172939/212417500000000000 : ℚ), (-1349759500268724431/1490074000000000000 : ℚ)]
            pairSlope := ![(240814217187/1514550781250 : ℚ), (4793294131899/1062087500000000 : ℚ), (53198711716196781/29103007812500000 : ℚ)]
            pairLower := ![(-1/64 : ℚ), (-101/952 : ℚ), (6327/8992 : ℚ)]
            pairUpper := ![(14861/41472 : ℚ), (383/3120 : ℚ), (13369/15232 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(475876092103/10000000000000 : ℚ),(59484511513/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(720070808091/5000000000000 : ℚ),(1440141616183/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(20923395767/10000000000000 : ℚ),(2615424471/1250000000000 : ℚ)⟩, ⟨(59430481743/156250000000 : ℚ),(3803550831553/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(148677725333/2500000000000 : ℚ),(594710901333/10000000000000 : ℚ)⟩, ⟨(31251545157/10000000000000 : ℚ),(15625772579/5000000000000 : ℚ)⟩, ⟨(698538711351/1000000000000 : ℚ),(6985387113511/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-31110602919783/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (119806121057409/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1066515226989417/35300000000000000 : ℚ), (-322954218909791/160130000000000000 : ℚ), (-1620108642689883153/1667375000000000000 : ℚ)]
            pairSlope := ![(87689152010709/275781250000000 : ℚ), (952032407262027/10008125000000000 : ℚ), (49846488732176647/26052734375000000 : ℚ)]
            pairLower := ![(13/128 : ℚ), (41/1904 : ℚ), (13269/17984 : ℚ)]
            pairUpper := ![(4583/10368 : ℚ), (37/156 : ℚ), (3403/3808 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(915017732933/10000000000000 : ℚ),(457508866467/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2218631871433/10000000000000 : ℚ),(1109315935717/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(315802573/10000000000000 : ℚ),(157901287/5000000000000 : ℚ)⟩, ⟨(880035367423/2000000000000 : ℚ),(1100044209279/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(137923464781/1250000000000 : ℚ),(1103387718249/10000000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(7381515318061/10000000000000 : ℚ),(3690757659031/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-12255322932409/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (46695511981063/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1030347955525661/35300000000000000 : ℚ), (-1204479720811/640520000000000 : ℚ), (-3301836578130451741/3334750000000000000 : ℚ)]
            pairSlope := ![(84296579096727/275781250000000 : ℚ), (886096787328207/10008125000000000 : ℚ), (50264531392482267/26052734375000000 : ℚ)]
            pairLower := ![(13/128 : ℚ), (41/1904 : ℚ), (13269/17984 : ℚ)]
            pairUpper := ![(4583/10368 : ℚ), (37/156 : ℚ), (3403/3808 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54711263091/625000000000 : ℚ),(875380209457/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1061261635933/5000000000000 : ℚ),(2122523271867/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(26065827/1000000000000 : ℚ),(260658271/10000000000000 : ℚ)⟩, ⟨(2166894313541/5000000000000 : ℚ),(4333788627083/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1059255893409/10000000000000 : ℚ),(105925589341/1000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(1835032601797/2500000000000 : ℚ),(7340130407189/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (3/8 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-49567968125599/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (160638070209543/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6014900951291723/74775000000000000 : ℚ), (1638918488638437/394130000000000000 : ℚ), (-571228396598073/416406250000000 : ℚ)]
            pairSlope := ![(3045727036296/6085205078125 : ℚ), (850953833208999/12316562500000000 : ℚ), (987634646598073/416406250000000 : ℚ)]
            pairLower := ![(7477/41472 : ℚ), (-189/3464 : ℚ), (15319/17984 : ℚ)]
            pairUpper := ![(701/1296 : ℚ), (37/156 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1457881415457/10000000000000 : ℚ),(728940707729/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1487389538977/5000000000000 : ℚ),(594955815591/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(97977303357/10000000000000 : ℚ),(48988651679/5000000000000 : ℚ)⟩, ⟨(971687453/2500000000000 : ℚ),(3886749813/10000000000000 : ℚ)⟩, ⟨(3242642977583/5000000000000 : ℚ),(6485285955167/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15222820673/80000000000 : ℚ),(951426292063/5000000000000 : ℚ)⟩, ⟨(5136274763/250000000000 : ℚ),(205450990521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-19695345763699/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (63152532825723/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11779711176997397/149550000000000000 : ℚ), (758467655065649/197065000000000000 : ℚ), (-36611517732299/26025390625000 : ℚ)]
            pairSlope := ![(47394171196947/97363281250000 : ℚ), (1585925187562443/24633125000000000 : ℚ), (62636908357299/26025390625000 : ℚ)]
            pairLower := ![(7477/41472 : ℚ), (-189/3464 : ℚ), (15319/17984 : ℚ)]
            pairUpper := ![(701/1296 : ℚ), (37/156 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1406810411691/10000000000000 : ℚ),(351702602923/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(358821209237/1250000000000 : ℚ),(2870569673897/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(89934039799/10000000000000 : ℚ),(449670199/50000000000 : ℚ)⟩, ⟨(3360708019/10000000000000 : ℚ),(168035401/500000000000 : ℚ)⟩, ⟨(1286697129027/2000000000000 : ℚ),(402092852821/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(11532960711/62500000000 : ℚ),(1845273713761/10000000000000 : ℚ)⟩, ⟨(191188645197/10000000000000 : ℚ),(95594322599/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-32185177119327/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (122395219347321/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1018711336871817/38570000000000000 : ℚ), (208583340555867/37987187500000000 : ℚ), (-16091968308647/11647949218750 : ℚ)]
            pairSlope := ![(12157110249741/37666015625000 : ℚ), (1127943566029329/37987187500000000 : ℚ), (27739917527397/11647949218750 : ℚ)]
            pairLower := ![(11/128 : ℚ), (-101/952 : ℚ), (28445/33216 : ℚ)]
            pairUpper := ![(1187/2592 : ℚ), (327/1732 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(946622856449/10000000000000 : ℚ),(18932457129/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2266578136061/10000000000000 : ℚ),(1133289068031/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(23407118219/10000000000000 : ℚ),(1170355911/500000000000 : ℚ)⟩, ⟨(6579277992767/10000000000000 : ℚ),(102801218637/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(24279092203/200000000000 : ℚ),(1213954610151/10000000000000 : ℚ)⟩, ⟨(110968479527/10000000000000 : ℚ),(13871059941/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-2537320523379/16000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (47734644279377/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-196910728527847/7714000000000000 : ℚ), (304662751291347/60779500000000000 : ℚ), (-1056257235433337/745468750000000 : ℚ)]
            pairSlope := ![(18723008632401/60265625000000 : ℚ), (1045617641584383/37987187500000000 : ℚ), (1801725985433337/745468750000000 : ℚ)]
            pairLower := ![(11/128 : ℚ), (-101/952 : ℚ), (28445/33216 : ℚ)]
            pairUpper := ![(1187/2592 : ℚ), (327/1732 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181237180241/2000000000000 : ℚ),(453092950603/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2169756558153/10000000000000 : ℚ),(1084878279077/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(20923395767/10000000000000 : ℚ),(2615424471/1250000000000 : ℚ)⟩, ⟨(25501821521/39062500000 : ℚ),(6528466309377/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(145932911733/1250000000000 : ℚ),(233492658773/2000000000000 : ℚ)⟩, ⟨(102093861083/10000000000000 : ℚ),(25523465271/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-5/8 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 0 (3/4 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-261216203911/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (-1181559564531/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-16780936580021/2285000000000000 : ℚ), (-1272324580226877/37770800000000000 : ℚ), (-3411345320041143/13010000000000000 : ℚ)]
          pairSlope := ![(-33622578972117/71406250000000 : ℚ), (-8016211953429687/23606750000000000 : ℚ), (46577234549769/48279296875000 : ℚ)]
          pairLower := ![(-205/324 : ℚ), (-129/281 : ℚ), (38/119 : ℚ)]
          pairUpper := ![(-1/64 : ℚ), (-101/952 : ℚ), (361/480 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(307313181/400000000000 : ℚ),(3841414763/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54701831691/5000000000000 : ℚ),(109403663383/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2905787808373/10000000000000 : ℚ),(1452893904187/5000000000000 : ℚ)⟩, ⟨(152754905923/1250000000000 : ℚ),(244407849477/2000000000000 : ℚ)⟩, ⟨(114651284249/2500000000000 : ℚ),(458605136997/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(23407118219/10000000000000 : ℚ),(1170355911/500000000000 : ℚ)⟩, ⟨(231679767437/500000000000 : ℚ),(4633595348741/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-94183255737/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (-2107555460879/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-28711159921197/3998750000000000 : ℚ), (-962155571161637/29508437500000000 : ℚ), (-1702976706759921/6505000000000000 : ℚ)]
          pairSlope := ![(-230034438459243/499843750000000 : ℚ), (-965099183305327/2950843750000000 : ℚ), (147615695352111/154493750000000 : ℚ)]
          pairLower := ![(-205/324 : ℚ), (-129/281 : ℚ), (38/119 : ℚ)]
          pairUpper := ![(-1/64 : ℚ), (-101/952 : ℚ), (361/480 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(420460963/625000000000 : ℚ),(6727375409/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47898987747/5000000000000 : ℚ),(19159595099/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(568007846987/2000000000000 : ℚ),(355004904367/1250000000000 : ℚ)⟩, ⟨(1175382779487/10000000000000 : ℚ),(36730711859/312500000000 : ℚ)⟩, ⟨(433162395557/10000000000000 : ℚ),(216581197779/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(20923395767/10000000000000 : ℚ),(2615424471/1250000000000 : ℚ)⟩, ⟨(4568055822787/10000000000000 : ℚ),(1142013955697/2500000000000 : ℚ)⟩] }
      )
      (.split 0 (5/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-1422630494947/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (17174771106471/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(63861859852443/2320000000000000 : ℚ), (-43751370975555777/1522610000000000000 : ℚ), (-4913500225139/5000000000000 : ℚ)]
            pairSlope := ![(-12864221372529/145000000000000 : ℚ), (-55747802991478143/190326250000000000 : ℚ), (9913500225139/5000000000000 : ℚ)]
            pairLower := ![(-151/432 : ℚ), (-215/519 : ℚ), (157/238 : ℚ)]
            pairUpper := ![(3/16 : ℚ), (-101/952 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41842073379/10000000000000 : ℚ),(2092103669/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159025658393/5000000000000 : ℚ),(318051316787/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(585371590559/10000000000000 : ℚ),(3658572441/62500000000 : ℚ)⟩, ⟨(463022376741/5000000000000 : ℚ),(926044753483/10000000000000 : ℚ)⟩, ⟨(1626077654469/5000000000000 : ℚ),(3252155308939/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(23407118219/10000000000000 : ℚ),(1170355911/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-529294074943/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (6322308428777/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(60113665262591/2320000000000000 : ℚ), (-10541810906602653/380652500000000000 : ℚ), (-405960584552587/405000000000000 : ℚ)]
            pairSlope := ![(-12291126156981/145000000000000 : ℚ), (-2671789224724557/9516312500000000 : ℚ), (810960584552587/405000000000000 : ℚ)]
            pairLower := ![(-151/432 : ℚ), (-215/519 : ℚ), (157/238 : ℚ)]
            pairUpper := ![(3/16 : ℚ), (-101/952 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37806719637/10000000000000 : ℚ),(18903359819/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(287377655853/10000000000000 : ℚ),(143688827927/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(277700272333/5000000000000 : ℚ),(555400544667/10000000000000 : ℚ)⟩, ⟨(886126104507/10000000000000 : ℚ),(221531526127/2500000000000 : ℚ)⟩, ⟨(1592602585913/5000000000000 : ℚ),(3185205171827/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(20923395767/10000000000000 : ℚ),(2615424471/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-84896317231/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (582272536257/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(12517716442069/685250000000000 : ℚ), (-181146737670026379/3616690000000000000 : ℚ), (-355887887160509/351250000000000 : ℚ)]
            pairSlope := ![(-92395450406277/428281250000000 : ℚ), (-169667486933464977/452086250000000000 : ℚ), (707137887160509/351250000000000 : ℚ)]
            pairLower := ![(-97/216 : ℚ), (-129/281 : ℚ), (585/866 : ℚ)]
            pairUpper := ![(413/5184 : ℚ), (-619/4152 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(499390101/2000000000000 : ℚ),(1248475253/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53914123727/10000000000000 : ℚ),(3369632733/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(230297142899/2000000000000 : ℚ),(17991964289/156250000000 : ℚ)⟩, ⟨(152754905923/1250000000000 : ℚ),(244407849477/2000000000000 : ℚ)⟩, ⟨(3467548386507/10000000000000 : ℚ),(866887096627/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5400570789/5000000000000 : ℚ),(10801141579/10000000000000 : ℚ)⟩, ⟨(58650257241/10000000000000 : ℚ),(29325128621/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-29979427769/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (1017209953023/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(479060823945621/27410000000000000 : ℚ), (-21985362939693187/452086250000000000 : ℚ), (-145271351643803/140500000000000 : ℚ)]
            pairSlope := ![(-2220992023167/10707031250000 : ℚ), (-163639592495935719/452086250000000000 : ℚ), (285771351643803/140500000000000 : ℚ)]
            pairLower := ![(-97/216 : ℚ), (-129/281 : ℚ), (585/866 : ℚ)]
            pairUpper := ![(413/5184 : ℚ), (-619/4152 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(133836731/625000000000 : ℚ),(2141387697/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23118408023/5000000000000 : ℚ),(46236816047/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6914399537/62500000000 : ℚ),(1106303925921/10000000000000 : ℚ)⟩, ⟨(1175382779487/10000000000000 : ℚ),(36730711859/312500000000 : ℚ)⟩, ⟨(3400199731089/10000000000000 : ℚ),(340019973109/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(237943541/250000000000 : ℚ),(9517741641/10000000000000 : ℚ)⟩, ⟨(26663158283/5000000000000 : ℚ),(53326316567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-11486897162591/200000000000000 : ℚ), (-17/10 : ℚ), (-1674852090929/40000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (63978592415409/200000000000000 : ℚ), (27/10 : ℚ), (-52434130091157/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12324962128045597/46885000000000000 : ℚ), (-7589495997519287/47474375000000000 : ℚ), (-16726288081876663/47885000000000000 : ℚ)]
            pairSlope := ![(-35831927886237/36628906250000 : ℚ), (-30474725925687669/47474375000000000 : ℚ), (82134460819281/74820312500000 : ℚ)]
            pairLower := ![(-62/81 : ℚ), (-43/81 : ℚ), (76/195 : ℚ)]
            pairUpper := ![(-2165/6912 : ℚ), (-1449/4496 : ℚ), (99/128 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61575444519/2500000000000 : ℚ),(246301778077/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1184788748433/10000000000000 : ℚ),(592394374217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194200481819/2000000000000 : ℚ),(121375301137/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4859012436997/10000000000000 : ℚ),(2429506218499/5000000000000 : ℚ)⟩, ⟨(1809069614079/10000000000000 : ℚ),(353333909/1953125000 : ℚ)⟩, ⟨(785422337473/10000000000000 : ℚ),(392711168737/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(435317636227/10000000000000 : ℚ),(108829409057/2500000000000 : ℚ)⟩, ⟨(9403372049/200000000000 : ℚ),(470168602451/10000000000000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-4442280689879/80000000000000 : ℚ), (-7/4 : ℚ), (-3219644673543/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (979214279659/3200000000000 : ℚ), (11/4 : ℚ), (-3989195733457/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12310266893606821/46885000000000000 : ℚ), (-119817624143298387/759590000000000000 : ℚ), (-16764937769869463/47885000000000000 : ℚ)]
            pairSlope := ![(-355082129622297/366289062500000 : ℚ), (-29780450838618849/47474375000000000 : ℚ), (163191017874651/149640625000000 : ℚ)]
            pairLower := ![(-62/81 : ℚ), (-43/81 : ℚ), (76/195 : ℚ)]
            pairUpper := ![(-2165/6912 : ℚ), (-1449/4496 : ℚ), (99/128 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(229974619537/10000000000000 : ℚ),(114987309769/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(278185874903/2500000000000 : ℚ),(1112743499613/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(906635393967/10000000000000 : ℚ),(56664712123/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(958900046897/2000000000000 : ℚ),(2397250117243/5000000000000 : ℚ)⟩, ⟨(876343672517/5000000000000 : ℚ),(350537469007/2000000000000 : ℚ)⟩, ⟨(749276647937/10000000000000 : ℚ),(374638323969/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(102692559787/2500000000000 : ℚ),(410770239149/10000000000000 : ℚ)⟩, ⟨(17771566841/400000000000 : ℚ),(222144585513/5000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-1387550645699/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-3381377896341/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15802085510983/171132812500000 : ℚ), (-9314044478863833/183770000000000000 : ℚ), (-18909439208895683/43670000000000000 : ℚ)]
            pairSlope := ![(-196270810201521/342265625000000 : ℚ), (-7586644731691851/22971250000000000 : ℚ), (41730578500689/34117187500000 : ℚ)]
            pairLower := ![(-1555/2592 : ℚ), (-251/648 : ℚ), (2789/6240 : ℚ)]
            pairUpper := ![(-613/3456 : ℚ), (-417/2248 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40810313107/10000000000000 : ℚ),(10202578277/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(313090545957/10000000000000 : ℚ),(156545272979/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2516851370811/10000000000000 : ℚ),(629212842703/2500000000000 : ℚ)⟩, ⟨(772443160543/10000000000000 : ℚ),(24138848767/312500000000 : ℚ)⟩, ⟨(568437342893/5000000000000 : ℚ),(1136874685787/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9375494857/1000000000000 : ℚ),(93754948571/10000000000000 : ℚ)⟩, ⟨(105807711161/10000000000000 : ℚ),(52903855581/5000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-516003872759/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-6220819974303/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-497111729453127/5476250000000000 : ℚ), (-1802256999971937/36754000000000000 : ℚ), (-19014544436450253/43670000000000000 : ℚ)]
            pairSlope := ![(-191757605641911/342265625000000 : ℚ), (-7276776129812727/22971250000000000 : ℚ), (83143633900431/68234375000000 : ℚ)]
            pairLower := ![(-1555/2592 : ℚ), (-251/648 : ℚ), (2789/6240 : ℚ)]
            pairUpper := ![(-613/3456 : ℚ), (-417/2248 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36857419481/10000000000000 : ℚ),(18428709741/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141382272143/5000000000000 : ℚ),(282764544287/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2453365983883/10000000000000 : ℚ),(613341495971/2500000000000 : ℚ)⟩, ⟨(147333485643/2000000000000 : ℚ),(92083428527/1250000000000 : ℚ)⟩, ⟨(136500991389/1250000000000 : ℚ),(1092007931113/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21497034113/2500000000000 : ℚ),(85988136453/10000000000000 : ℚ)⟩, ⟨(97260009401/10000000000000 : ℚ),(48630004701/5000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (7/8 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-53121069389/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (-86686173189/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-143396623836513/13490000000000000 : ℚ), (-155739173705753877/2121815000000000000 : ℚ), (-17864134289257/17000000000000 : ℚ)]
            pairSlope := ![(-160087056115311/421562500000000 : ℚ), (-6003750735328577/13261343750000000 : ℚ), (34864134289257/17000000000000 : ℚ)]
            pairLower := ![(-79/144 : ℚ), (-301/605 : ℚ), (271/390 : ℚ)]
            pairUpper := ![(-73/2592 : ℚ), (-417/2248 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195298049/1250000000000 : ℚ),(1562384393/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40132487587/10000000000000 : ℚ),(10033121897/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(98851763659/500000000000 : ℚ),(1977035273181/10000000000000 : ℚ)⟩, ⟨(1518413395777/10000000000000 : ℚ),(759206697889/5000000000000 : ℚ)⟩, ⟨(1871167435579/5000000000000 : ℚ),(3742334871159/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(651864349/10000000000000 : ℚ),(13037287/200000000000 : ℚ)⟩, ⟨(105807711161/10000000000000 : ℚ),(52903855581/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-18596470197/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (-750642848659/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1114241455849/107920000000000 : ℚ), (-19007581522568589/265226875000000000 : ℚ), (-127681422943267/119000000000000 : ℚ)]
            pairSlope := ![(-155359999543401/421562500000000 : ℚ), (-4654961817669031/10609075000000000 : ℚ), (246681422943267/119000000000000 : ℚ)]
            pairLower := ![(-79/144 : ℚ), (-301/605 : ℚ), (271/390 : ℚ)]
            pairUpper := ![(-73/2592 : ℚ), (-417/2248 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(664159649/5000000000000 : ℚ),(1328319299/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8530032371/2500000000000 : ℚ),(6824025897/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(479642498353/2500000000000 : ℚ),(1918569993413/10000000000000 : ℚ)⟩, ⟨(1466326159711/10000000000000 : ℚ),(45822692491/312500000000 : ℚ)⟩, ⟨(1837417654573/5000000000000 : ℚ),(3674835309147/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(545307691/10000000000000 : ℚ),(136326923/2500000000000 : ℚ)⟩, ⟨(97260009401/10000000000000 : ℚ),(48630004701/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 2 (-13/16 : ℚ)
          (.cell
            { offset := ![(-260644502897461/200000000000000 : ℚ), (-163051373441549/200000000000000 : ℚ), (-17/10 : ℚ), (-3433546954821/200000000000000 : ℚ)]
              slope := ![(-456788743414569/200000000000000 : ℚ), (339973180460829/200000000000000 : ℚ), (27/10 : ℚ), (-29910197986443/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1114133842075397/6585000000000000 : ℚ), (-3104535663460573/17027875000000000 : ℚ), (-20594868214267/18750000000000 : ℚ)]
              pairSlope := ![(-12681284259447/17148437500000 : ℚ), (-11650807904758407/17027875000000000 : ℚ), (39344868214267/18750000000000 : ℚ)]
              pairLower := ![(-35/54 : ℚ), (-43/81 : ℚ), (499/694 : ℚ)]
              pairUpper := ![(-923/3456 : ℚ), (-3457/9680 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5049333757/500000000000 : ℚ),(100986675141/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(6295799638163/10000000000000 : ℚ),(1573949909541/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69236569413/1250000000000 : ℚ),(110778511061/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3101134255037/10000000000000 : ℚ),(1550567127519/5000000000000 : ℚ)⟩, ⟨(1809069614079/10000000000000 : ℚ),(353333909/1953125000 : ℚ)⟩, ⟨(4103939057227/10000000000000 : ℚ),(1025984764307/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(283071086271/10000000000000 : ℚ),(4422985723/156250000000 : ℚ)⟩, ⟨(38770810267/625000000000 : ℚ),(620332964273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-1298476328671/80000000000000 : ℚ)]
              slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (-11191547339489/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-367896660829417/2195000000000000 : ℚ), (-49106353557052847/272446000000000000 : ℚ), (-72948537753223/65000000000000 : ℚ)]
              pairSlope := ![(-12463341023619/17148437500000 : ℚ), (-2850823820859399/4256968750000000 : ℚ), (137948537753223/65000000000000 : ℚ)]
              pairLower := ![(-35/54 : ℚ), (-43/81 : ℚ), (499/694 : ℚ)]
              pairUpper := ![(-923/3456 : ℚ), (-3457/9680 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(92748309189/10000000000000 : ℚ),(9274830919/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(508706697249/10000000000000 : ℚ),(2034826789/40000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3034619767233/10000000000000 : ℚ),(1517309883617/5000000000000 : ℚ)⟩, ⟨(876343672517/5000000000000 : ℚ),(350537469007/2000000000000 : ℚ)⟩, ⟨(1009201681341/2500000000000 : ℚ),(807361345073/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(264988428651/10000000000000 : ℚ),(66247107163/2500000000000 : ℚ)⟩, ⟨(294602254119/5000000000000 : ℚ),(589204508239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-44235599243/40000000000000 : ℚ)]
              slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-5320221624747/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-25859602801243/515000000000000 : ℚ), (-776879714519337/12620000000000000 : ℚ), (-339017205789063/294531250000000 : ℚ)]
              pairSlope := ![(-6483768698799/16093750000000 : ℚ), (-113058120823263/315500000000000 : ℚ), (633548455789063/294531250000000 : ℚ)]
              pairLower := ![(-853/1728 : ℚ), (-251/648 : ℚ), (16553/22208 : ℚ)]
              pairUpper := ![(-235/1728 : ℚ), (-1049/4840 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6505235181/10000000000000 : ℚ),(3252617591/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2463065567/250000000000 : ℚ),(98522622681/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(371650139231/2500000000000 : ℚ),(59464022277/400000000000 : ℚ)⟩, ⟨(772443160543/10000000000000 : ℚ),(24138848767/312500000000 : ℚ)⟩, ⟨(282664739307/625000000000 : ℚ),(4522635828913/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(22881534151/5000000000000 : ℚ),(45763068303/10000000000000 : ℚ)⟩, ⟨(40267192451/2500000000000 : ℚ),(32213753961/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-79501878369/80000000000000 : ℚ)]
              slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-378420794037/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-301905092019751/6180000000000000 : ℚ), (-19967546361401327/334430000000000000 : ℚ), (-26665218538527/22656250000000 : ℚ)]
              pairSlope := ![(-12542612427549/32187500000000 : ℚ), (-2878818428861793/8360750000000000 : ℚ), (49321468538527/22656250000000 : ℚ)]
              pairLower := ![(-853/1728 : ℚ), (-251/648 : ℚ), (16553/22208 : ℚ)]
              pairUpper := ![(-235/1728 : ℚ), (-1049/4840 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1419676399/2500000000000 : ℚ),(5678705597/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86004725917/10000000000000 : ℚ),(43002362959/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(358760453637/2500000000000 : ℚ),(1435041814549/10000000000000 : ℚ)⟩, ⟨(147333485643/2000000000000 : ℚ),(92083428527/1250000000000 : ℚ)⟩, ⟨(44566649193/100000000000 : ℚ),(4456664919301/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(41418211487/10000000000000 : ℚ),(1294319109/312500000000 : ℚ)⟩, ⟨(149213407429/10000000000000 : ℚ),(14921340743/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (3/4 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 3 (3/4 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-604941137219/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (10024431174873/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(583553252319723/44390000000000000 : ℚ), (625176391278303/553835000000000000 : ℚ), (-2083748252255628761/4956370000000000000 : ℚ)]
        pairSlope := ![(-37784401355691/346796875000000 : ℚ), (-881885982818533/17307343750000000 : ℚ), (9254385381960537/7744328125000000 : ℚ)]
        pairLower := ![(-1693/5184 : ℚ), (-417/2248 : ℚ), (851/1904 : ℚ)]
        pairUpper := ![(13/128 : ℚ), (41/1904 : ℚ), (9743/12480 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17792386387/10000000000000 : ℚ),(4448096597/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185637614349/10000000000000 : ℚ),(3712752287/200000000000 : ℚ)⟩]
        lowerPowers := ![⟨(48727968547/1000000000000 : ℚ),(487279685471/10000000000000 : ℚ)⟩, ⟨(105807711161/10000000000000 : ℚ),(52903855581/5000000000000 : ℚ)⟩, ⟨(568432718553/5000000000000 : ℚ),(1136865437107/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(315802573/10000000000000 : ℚ),(157901287/5000000000000 : ℚ)⟩, ⟨(256248257461/500000000000 : ℚ),(5124965149221/10000000000000 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-221534132131/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (726435511329/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(274009545640301/22195000000000000 : ℚ), (286600464771027/276917500000000000 : ℚ), (-20939156696873991/49563700000000000 : ℚ)]
        pairSlope := ![(-1432747245033/13871875000000 : ℚ), (-3243561302469509/69229375000000000 : ℚ), (18424379299795833/15488656250000000 : ℚ)]
        pairLower := ![(-1693/5184 : ℚ), (-417/2248 : ℚ), (851/1904 : ℚ)]
        pairUpper := ![(13/128 : ℚ), (41/1904 : ℚ), (9743/12480 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15823866579/10000000000000 : ℚ),(791193329/500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165098979847/10000000000000 : ℚ),(20637372481/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(460763325867/10000000000000 : ℚ),(115190831467/2500000000000 : ℚ)⟩, ⟨(97260009401/10000000000000 : ℚ),(48630004701/5000000000000 : ℚ)⟩, ⟨(1091998882919/10000000000000 : ℚ),(27299972073/250000000000 : ℚ)⟩]
        upperPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(26065827/1000000000000 : ℚ),(260658271/10000000000000 : ℚ)⟩, ⟨(79092417163/156250000000 : ℚ),(5061914698433/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-192375689269/8000000000000 : ℚ)]
        slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (7395947522667/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(8883398162549/726250000000000 : ℚ), (219862980614613/132331250000000000 : ℚ), (-46501386897497813/88670000000000000 : ℚ)]
        pairSlope := ![(3110101078167/158867187500000 : ℚ), (1868186854729671/66165625000000000 : ℚ), (9323458697268261/6927343750000000 : ℚ)]
        pairLower := ![(-1799/10368 : ℚ), (-219/4496 : ℚ), (1945/3808 : ℚ)]
        pairUpper := ![(7/32 : ℚ), (71/476 : ℚ), (505/624 : ℚ)]
        anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17681589087/1250000000000 : ℚ),(141452712697/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(342404977901/5000000000000 : ℚ),(684809955803/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(88350227473/10000000000000 : ℚ),(44175113737/5000000000000 : ℚ)⟩, ⟨(1430665477/5000000000000 : ℚ),(572266191/2000000000000 : ℚ)⟩, ⟨(815025510353/5000000000000 : ℚ),(1630051020707/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(1411979324587/2500000000000 : ℚ),(5647917298349/10000000000000 : ℚ)⟩] }
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-1830169767367/80000000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (13923384197283/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(13112250007163/1162000000000000 : ℚ), (317596355116487/211730000000000000 : ℚ), (-46894040115981801/88670000000000000 : ℚ)]
        pairSlope := ![(584142011937/31773437500000 : ℚ), (68135214743701/2646625000000000 : ℚ), (1862097253817619/1385468750000000 : ℚ)]
        pairLower := ![(-1799/10368 : ℚ), (-219/4496 : ℚ), (1945/3808 : ℚ)]
        pairUpper := ![(7/32 : ℚ), (71/476 : ℚ), (505/624 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130726411953/10000000000000 : ℚ),(65363205977/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(158220274969/2500000000000 : ℚ),(632881099877/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(10117762803/1250000000000 : ℚ),(3237684097/400000000000 : ℚ)⟩, ⟨(2460078603/10000000000000 : ℚ),(615019651/2500000000000 : ℚ)⟩, ⟨(788101829533/5000000000000 : ℚ),(1576203659067/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(698559947207/1250000000000 : ℚ),(5588479577657/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 0 (5/8 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-9551050815717/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (56959854735987/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(126168688558237/13055000000000000 : ℚ), (647271745329673/843005000000000000 : ℚ), (-8096723345509/7312500000000 : ℚ)]
          pairSlope := ![(8299178542323/101992187500000 : ℚ), (-900698563687587/26343906250000000 : ℚ), (15409223345509/7312500000000 : ℚ)]
          pairLower := ![(-667/6912 : ℚ), (-619/4152 : ℚ), (2755/3808 : ℚ)]
          pairUpper := ![(9/32 : ℚ), (41/1904 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70228314821/2500000000000 : ℚ),(56182651857/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52740606237/500000000000 : ℚ),(1054812124741/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(906107419/500000000000 : ℚ),(18122148381/10000000000000 : ℚ)⟩, ⟨(58650257241/10000000000000 : ℚ),(29325128621/5000000000000 : ℚ)⟩, ⟨(521622846063/1250000000000 : ℚ),(834596553701/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(315802573/10000000000000 : ℚ),(157901287/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-3681036557783/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (21720391569063/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(235107716576599/26110000000000000 : ℚ), (234626277605891/337202000000000000 : ℚ), (-372324760619717/329062500000000 : ℚ)]
          pairSlope := ![(1953265203387/25498046875000 : ℚ), (-409673515252407/13171953125000000 : ℚ), (701387260619717/329062500000000 : ℚ)]
          pairLower := ![(-667/6912 : ℚ), (-619/4152 : ℚ), (2755/3808 : ℚ)]
          pairUpper := ![(9/32 : ℚ), (41/1904 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(262931182697/10000000000000 : ℚ),(131465591349/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(493645262933/5000000000000 : ℚ),(987290525867/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(403065657/250000000000 : ℚ),(16122626281/10000000000000 : ℚ)⟩, ⟨(26663158283/5000000000000 : ℚ),(53326316567/10000000000000 : ℚ)⟩, ⟨(1026497351639/2500000000000 : ℚ),(4105989406557/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(26065827/1000000000000 : ℚ),(260658271/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-16270116759879/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (79657575801453/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6125404635519/1475600000000000 : ℚ), (61259243651169/102311875000000000 : ℚ), (-119252428921807447/118072250000000000 : ℚ)]
            pairSlope := ![(10148892017661/72050781250000 : ℚ), (3617711921398407/102311875000000000 : ℚ), (72236875801955151/36897578125000000 : ℚ)]
            pairLower := ![(415/13824 : ℚ), (-137/8304 : ℚ), (5753/7616 : ℚ)]
            pairUpper := ![(19/64 : ℚ), (71/476 : ℚ), (12451/13856 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(478532845877/10000000000000 : ℚ),(239266422939/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1475140292619/10000000000000 : ℚ),(73757014631/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(774495329/10000000000000 : ℚ),(77449533/1000000000000 : ℚ)⟩, ⟨(38460039/2500000000000 : ℚ),(153840157/10000000000000 : ℚ)⟩, ⟨(937739219349/2000000000000 : ℚ),(2344348048373/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(7492541684571/10000000000000 : ℚ),(1873135421143/2500000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-1266553983693/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (30676791023637/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1164813832247/297500000000000 : ℚ), (35561946834053/65479600000000000 : ℚ), (-152003526617108183/147590312500000000 : ℚ)]
            pairSlope := ![(77041101969/581054687500 : ℚ), (822574885483659/25577968750000000 : ℚ), (145780455098650827/73795156250000000 : ℚ)]
            pairLower := ![(415/13824 : ℚ), (-137/8304 : ℚ), (5753/7616 : ℚ)]
            pairUpper := ![(19/64 : ℚ), (71/476 : ℚ), (12451/13856 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22617035423/500000000000 : ℚ),(452340708461/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1394399591983/10000000000000 : ℚ),(87149974499/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(649964327/10000000000000 : ℚ),(81245541/1250000000000 : ℚ)⟩, ⟨(62648601/5000000000000 : ℚ),(125297203/10000000000000 : ℚ)⟩, ⟨(1155847305609/2500000000000 : ℚ),(4623389222437/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(7452594398337/10000000000000 : ℚ),(3726297199169/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-26366756788779/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (107954074593567/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-327867633643971/13030000000000000 : ℚ), (61259243651169/102311875000000000 : ℚ), (-8656334333629/6064453125000 : ℚ)]
            pairSlope := ![(3255405037407/12724609375000 : ℚ), (3617711921398407/102311875000000000 : ℚ), (14720787458629/6064453125000 : ℚ)]
            pairLower := ![(8953/82944 : ℚ), (-137/8304 : ℚ), (13369/15232 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (71/476 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(775492846727/10000000000000 : ℚ),(96936605841/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199914952951/1000000000000 : ℚ),(1999149529511/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(24524250539/10000000000000 : ℚ),(1226212527/500000000000 : ℚ)⟩, ⟨(38460039/2500000000000 : ℚ),(153840157/10000000000000 : ℚ)⟩, ⟨(1406220337803/2000000000000 : ℚ),(878887711127/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(58729833443/10000000000000 : ℚ),(14682458361/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-10354817707161/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (41947355410807/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-267542230985047/11075500000000000 : ℚ), (35561946834053/65479600000000000 : ℚ), (-71064019497397/48515625000000 : ℚ)]
            pairSlope := ![(2112299793387/8652734375000 : ℚ), (822574885483659/25577968750000000 : ℚ), (119579644497397/48515625000000 : ℚ)]
            pairLower := ![(8953/82944 : ℚ), (-137/8304 : ℚ), (13369/15232 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (71/476 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11556716191/156250000000 : ℚ),(29585193449/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(953348986609/5000000000000 : ℚ),(1906697973219/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2742615573/1250000000000 : ℚ),(4388184917/2000000000000 : ℚ)⟩, ⟨(62648601/5000000000000 : ℚ),(125297203/10000000000000 : ℚ)⟩, ⟨(698538711351/1000000000000 : ℚ),(6985387113511/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(26700005039/5000000000000 : ℚ),(53400010079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-2548137518583/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (24789603318831/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1200188828500643/236650000000000000 : ℚ), (-1001672590001673/985872500000000000 : ℚ), (-8022987844498340469/8321095000000000000 : ℚ)]
            pairSlope := ![(-5607686540511/231103515625000 : ℚ), (-3081690978699639/49293625000000000 : ℚ), (49503872217107919/26003421875000000 : ℚ)]
            pairLower := ![(-613/3456 : ℚ), (-417/2248 : ℚ), (10203/13856 : ℚ)]
            pairUpper := ![(8953/82944 : ℚ), (-137/8304 : ℚ), (22223/24960 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74945221133/10000000000000 : ℚ),(37472610567/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(229533364063/5000000000000 : ℚ),(459066728127/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9375494857/1000000000000 : ℚ),(93754948571/10000000000000 : ℚ)⟩, ⟨(105807711161/10000000000000 : ℚ),(52903855581/5000000000000 : ℚ)⟩, ⟨(4376662242317/10000000000000 : ℚ),(2188331121159/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(24524250539/10000000000000 : ℚ),(1226212527/500000000000 : ℚ)⟩, ⟨(38460039/2500000000000 : ℚ),(153840157/10000000000000 : ℚ)⟩, ⟨(3654070216827/5000000000000 : ℚ),(1461628086731/2000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-191666134049/16000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (9224480235553/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1092646668158229/236650000000000000 : ℚ), (-230624011801191/246468125000000000 : ℚ), (-16348722206891746951/16642190000000000000 : ℚ)]
            pairSlope := ![(-1296956040327/57775878906250 : ℚ), (-14166029292389961/246468125000000000 : ℚ), (24955790087915739/13001710937500000 : ℚ)]
            pairLower := ![(-613/3456 : ℚ), (-417/2248 : ℚ), (10203/13856 : ℚ)]
            pairUpper := ![(8953/82944 : ℚ), (-137/8304 : ℚ), (22223/24960 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6845219073/1000000000000 : ℚ),(68452190731/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(419294556161/10000000000000 : ℚ),(209647278081/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(21497034113/2500000000000 : ℚ),(85988136453/10000000000000 : ℚ)⟩, ⟨(97260009401/10000000000000 : ℚ),(48630004701/5000000000000 : ℚ)⟩, ⟨(431020109541/1000000000000 : ℚ),(4310201095411/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2742615573/1250000000000 : ℚ),(4388184917/2000000000000 : ℚ)⟩, ⟨(62648601/5000000000000 : ℚ),(125297203/10000000000000 : ℚ)⟩, ⟨(1816455647451/2500000000000 : ℚ),(1453164517961/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-259130598528809/200000000000000 : ℚ), (-17/10 : ℚ), (-6083562894987/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (455116426637229/200000000000000 : ℚ), (27/10 : ℚ), (42877429296867/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2762923498817/534375000000000 : ℚ), (-1001672590001673/985872500000000000 : ℚ), (-803016853642127/570781250000000 : ℚ)]
            pairSlope := ![(109140606783/3710937500000 : ℚ), (-3081690978699639/49293625000000000 : ℚ), (1373798103642127/570781250000000 : ℚ)]
            pairLower := ![(-2131/20736 : ℚ), (-417/2248 : ℚ), (24059/27712 : ℚ)]
            pairUpper := ![(1927/10368 : ℚ), (-137/8304 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(178928320439/10000000000000 : ℚ),(4473208011/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(8428081974763/10000000000000 : ℚ),(2107020493691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39701323423/500000000000 : ℚ),(794026468461/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5369796971/2500000000000 : ℚ),(4295837577/2000000000000 : ℚ)⟩, ⟨(105807711161/10000000000000 : ℚ),(52903855581/5000000000000 : ℚ)⟩, ⟨(21335175349/31250000000 : ℚ),(6827256111681/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(106366326493/10000000000000 : ℚ),(53183163247/5000000000000 : ℚ)⟩, ⟨(38460039/2500000000000 : ℚ),(153840157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-2325141171343/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (16214362035729/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(282254892065021/59850000000000000 : ℚ), (-230624011801191/246468125000000000 : ℚ), (-63372083913211/43906250000000 : ℚ)]
            pairSlope := ![(707521784679/25976562500000 : ℚ), (-14166029292389961/246468125000000000 : ℚ), (107278333913211/43906250000000 : ℚ)]
            pairLower := ![(-2131/20736 : ℚ), (-417/2248 : ℚ), (24059/27712 : ℚ)]
            pairUpper := ![(1927/10368 : ℚ), (-137/8304 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(166081512237/10000000000000 : ℚ),(83040756119/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(737016456169/10000000000000 : ℚ),(73701645617/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(766779991/400000000000 : ℚ),(149761717/78125000000 : ℚ)⟩, ⟨(97260009401/10000000000000 : ℚ),(48630004701/5000000000000 : ℚ)⟩, ⟨(423698276433/625000000000 : ℚ),(6779172422929/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(48891515703/5000000000000 : ℚ),(97783031407/10000000000000 : ℚ)⟩, ⟨(62648601/5000000000000 : ℚ),(125297203/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-9492888696507/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (56741212559187/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(6183835327167/2120000000000000 : ℚ), (4167774604159203/3845450000000000000 : ℚ), (-154928245521800887/149003000000000000 : ℚ)]
            pairSlope := ![(544672062207/8281250000000 : ℚ), (491984822985909/30042578125000000 : ℚ), (23197021182100467/11640859375000000 : ℚ)]
            pairLower := ![(-287/6912 : ℚ), (-219/4496 : ℚ), (21249/27712 : ℚ)]
            pairUpper := ![(4651/20736 : ℚ), (241/2076 : ℚ), (1129/1248 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(279202608719/10000000000000 : ℚ),(3490032609/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52538159777/500000000000 : ℚ),(1050763195541/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(929653387/5000000000000 : ℚ),(74372271/400000000000 : ℚ)⟩, ⟨(1430665477/5000000000000 : ℚ),(572266191/2000000000000 : ℚ)⟩, ⟨(4882145189343/10000000000000 : ℚ),(152567037167/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(44173078599/2500000000000 : ℚ),(176692314397/10000000000000 : ℚ)⟩, ⟨(14924582001/5000000000000 : ℚ),(29849164003/10000000000000 : ℚ)⟩, ⟨(305178724881/400000000000 : ℚ),(3814734061013/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-3658206679859/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (21634569832029/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(74276081901657/27560000000000000 : ℚ), (3712769297133311/3845450000000000000 : ℚ), (-790321337782946009/745015000000000000 : ℚ)]
            pairSlope := ![(6576470960877/107656250000000 : ℚ), (3550041561966369/240340625000000000 : ℚ), (11709389692115037/5820429687500000 : ℚ)]
            pairLower := ![(-287/6912 : ℚ), (-219/4496 : ℚ), (21249/27712 : ℚ)]
            pairUpper := ![(4651/20736 : ℚ), (241/2076 : ℚ), (1129/1248 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(261300477131/10000000000000 : ℚ),(65325119283/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(983389537819/10000000000000 : ℚ),(49169476891/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1585860419/10000000000000 : ℚ),(79293021/500000000000 : ℚ)⟩, ⟨(2460078603/10000000000000 : ℚ),(615019651/2500000000000 : ℚ)⟩, ⟨(4817749577541/10000000000000 : ℚ),(2408874788771/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(163967859453/10000000000000 : ℚ),(81983929727/5000000000000 : ℚ)⟩, ⟨(13401137437/5000000000000 : ℚ),(214418199/80000000000 : ℚ)⟩, ⟨(1518267257469/2000000000000 : ℚ),(3795668143673/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-15707705365003/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (77912591945877/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-360367718878981/110970000000000000 : ℚ), (4167774604159203/3845450000000000000 : ℚ), (-6321301970179/4390625000000 : ℚ)]
            pairSlope := ![(179960142719/1337890625000 : ℚ), (491984822985909/30042578125000000 : ℚ), (10711926970179/4390625000000 : ℚ)]
            pairLower := ![(1015/41472 : ℚ), (-219/4496 : ℚ), (48961/55424 : ℚ)]
            pairUpper := ![(757/2592 : ℚ), (241/2076 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(461991334263/10000000000000 : ℚ),(57748916783/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57713031071/400000000000 : ℚ),(180353222097/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111547509/2500000000000 : ℚ),(446190037/10000000000000 : ℚ)⟩, ⟨(1430665477/5000000000000 : ℚ),(572266191/2000000000000 : ℚ)⟩, ⟨(3577515471627/5000000000000 : ℚ),(1431006188651/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(180183237737/5000000000000 : ℚ),(14414659019/400000000000 : ℚ)⟩, ⟨(14924582001/5000000000000 : ℚ),(29849164003/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-6109882550517/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (29985242831093/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-678902789903/221940000000000 : ℚ), (3712769297133311/3845450000000000000 : ℚ), (-18652423804489/12623046875000 : ℚ)]
            pairSlope := ![(67697422013/535156250000 : ℚ), (3550041561966369/240340625000000000 : ℚ), (31275470679489/12623046875000 : ℚ)]
            pairLower := ![(1015/41472 : ℚ), (-219/4496 : ℚ), (48961/55424 : ℚ)]
            pairUpper := ![(757/2592 : ℚ), (241/2076 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(218210091089/5000000000000 : ℚ),(436420182179/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1362965583231/10000000000000 : ℚ),(10648168619/78125000000 : ℚ)⟩]
            lowerPowers := ![⟨(185321337/5000000000000 : ℚ),(14825707/400000000000 : ℚ)⟩, ⟨(2460078603/10000000000000 : ℚ),(615019651/2500000000000 : ℚ)⟩, ⟨(7110811022679/10000000000000 : ℚ),(177770275567/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(338857752739/10000000000000 : ℚ),(16942887637/500000000000 : ℚ)⟩, ⟨(13401137437/5000000000000 : ℚ),(214418199/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 3 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 3 (3/4 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-523939109/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-118266462909/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-889698150541323/81470000000000000 : ℚ), (-734566698235407/142114000000000000 : ℚ), (-3191737932724601/6070000000000000 : ℚ)]
        pairSlope := ![(-2660152429944/9945068359375 : ℚ), (-497350892621853/4441062500000000 : ℚ), (6426191941557/4742187500000 : ℚ)]
        pairLower := ![(-563/1296 : ℚ), (-79/324 : ℚ), (121/240 : ℚ)]
        pairUpper := ![(-287/6912 : ℚ), (-219/4496 : ℚ), (105/128 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3852493/2500000000000 : ℚ),(15409973/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2190119683/10000000000000 : ℚ),(547529921/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(526391861771/5000000000000 : ℚ),(1052783723543/10000000000000 : ℚ)⟩, ⟨(55342863671/2500000000000 : ℚ),(44274290937/2000000000000 : ℚ)⟩, ⟨(196725274621/1250000000000 : ℚ),(1573802196969/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(929653387/5000000000000 : ℚ),(74372271/400000000000 : ℚ)⟩, ⟨(1430665477/5000000000000 : ℚ),(572266191/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-168382393/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-37606007703/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-855150297840381/81470000000000000 : ℚ), (-3440912502268753/710570000000000000 : ℚ), (-1609649394636703/3035000000000000 : ℚ)]
        pairSlope := ![(-81665150426541/318242187500000 : ℚ), (-4639346321666319/44410625000000000 : ℚ), (1283813658039/948437500000 : ℚ)]
        pairLower := ![(-563/1296 : ℚ), (-79/324 : ℚ), (121/240 : ℚ)]
        pairUpper := ![(-287/6912 : ℚ), (-219/4496 : ℚ), (105/128 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(751707/625000000000 : ℚ),(12027313/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(854681993/5000000000000 : ℚ),(1709363987/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(6311234963/62500000000 : ℚ),(1009797594081/10000000000000 : ℚ)⟩, ⟨(103144417441/5000000000000 : ℚ),(206288834883/10000000000000 : ℚ)⟩, ⟨(1520823636461/10000000000000 : ℚ),(760411818231/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1585860419/10000000000000 : ℚ),(79293021/500000000000 : ℚ)⟩, ⟨(2460078603/10000000000000 : ℚ),(615019651/2500000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
    )
    (.split 0 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-1645554962301/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (18823324033233/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(137031395455057/21810000000000000 : ℚ), (5247371545746507/4472390000000000000 : ℚ), (-1730622269334832591/2847445000000000000 : ℚ)]
          pairSlope := ![(-137845302183/2839843750000 : ℚ), (9639321887129/3494054687500000 : ℚ), (25936701020673651/17796531250000000 : ℚ)]
          pairLower := ![(-1529/6912 : ℚ), (-739/9680 : ℚ), (3503/6240 : ℚ)]
          pairUpper := ![(163/1728 : ℚ), (99/1124 : ℚ), (4577/5552 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(302491721/62500000000 : ℚ),(48398675361/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(348580074689/10000000000000 : ℚ),(34858007469/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(85102074213/5000000000000 : ℚ),(170204148427/10000000000000 : ℚ)⟩, ⟨(2406669907/2500000000000 : ℚ),(9626679629/10000000000000 : ℚ)⟩, ⟨(2103729895447/10000000000000 : ℚ),(262966236931/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(4260675389/2500000000000 : ℚ),(17042701557/10000000000000 : ℚ)⟩, ⟨(3540674423/2500000000000 : ℚ),(14162697693/10000000000000 : ℚ)⟩, ⟨(5936834309941/10000000000000 : ℚ),(2968417154971/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-613886463369/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (6947871622483/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(25213371860233/4362000000000000 : ℚ), (4632583623628369/4472390000000000000 : ℚ), (-109336115373957123/177965312500000000 : ℚ)]
          pairSlope := ![(-1284232517631/28398437500000 : ℚ), (69326123349659/27952437500000000 : ℚ), (51911480493288429/35593062500000000 : ℚ)]
          pairLower := ![(-1529/6912 : ℚ), (-739/9680 : ℚ), (3503/6240 : ℚ)]
          pairUpper := ![(163/1728 : ℚ), (99/1124 : ℚ), (4577/5552 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5481129137/1250000000000 : ℚ),(43849033097/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78953086619/2500000000000 : ℚ),(315812346477/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(31567509839/2000000000000 : ℚ),(39459387299/2500000000000 : ℚ)⟩, ⟨(1058095789/1250000000000 : ℚ),(8464766313/10000000000000 : ℚ)⟩, ⟨(510966896293/2500000000000 : ℚ),(2043867585173/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3786261809/2500000000000 : ℚ),(15145047237/10000000000000 : ℚ)⟩, ⟨(1254265363/1000000000000 : ℚ),(12542653631/10000000000000 : ℚ)⟩, ⟨(1175957149537/2000000000000 : ℚ),(2939892873843/5000000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-317521128439/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (6680376075051/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-17689444325271/10534000000000000 : ℚ), (74084391016961/64435000000000000 : ℚ), (-1858939096522139/3137500000000000 : ℚ)]
            pairSlope := ![(-23346563088411/205742187500000 : ℚ), (-27691792356591/3221750000000000 : ℚ), (17267815394679/12255859375000 : ℚ)]
            pairLower := ![(-697/2592 : ℚ), (-65/648 : ℚ), (6619/11104 : ℚ)]
            pairUpper := ![(-103/6912 : ℚ), (31/484 : ℚ), (49/64 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9338856717/10000000000000 : ℚ),(4669428359/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15463833507/1250000000000 : ℚ),(123710668057/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(144173025651/5000000000000 : ℚ),(288346051303/10000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(2473687904619/10000000000000 : ℚ),(123684395231/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(116877371/10000000000000 : ℚ),(29219343/2500000000000 : ℚ)⟩, ⟨(239692303/400000000000 : ℚ),(749038447/1250000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-114898954251/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (2391796141779/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-82907690519251/52670000000000000 : ℚ), (13114411657953/12887000000000000 : ℚ), (-234661845388753/392187500000000 : ℚ)]
            pairSlope := ![(-21863846047923/205742187500000 : ℚ), (-12458185951959/1610875000000000 : ℚ), (276131589428709/196093750000000 : ℚ)]
            pairLower := ![(-697/2592 : ℚ), (-65/648 : ℚ), (6619/11104 : ℚ)]
            pairUpper := ![(-103/6912 : ℚ), (31/484 : ℚ), (49/64 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8207068159/10000000000000 : ℚ),(1602943/1953125000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27179501611/2500000000000 : ℚ),(21743601289/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27001873447/1000000000000 : ℚ),(270018734471/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(2410518960837/10000000000000 : ℚ),(1205259480419/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(94709187/10000000000000 : ℚ),(23677297/2500000000000 : ℚ)⟩, ⟨(5222998649/10000000000000 : ℚ),(104459973/200000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-919402904423/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (13047335865333/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(12556389117473/5368000000000000 : ℚ), (74084391016961/64435000000000000 : ℚ), (-54252501432687569/65150000000000000 : ℚ)]
            pairSlope := ![(-2932896620493/41937500000000 : ℚ), (-27691792356591/3221750000000000 : ℚ), (883638925368513/508984375000000 : ℚ)]
            pairLower := ![(-2351/10368 : ℚ), (-65/648 : ℚ), (30961/44416 : ℚ)]
            pairUpper := ![(37/1152 : ℚ), (31/484 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27041261893/10000000000000 : ℚ),(13520630947/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(241617330839/10000000000000 : ℚ),(6040433271/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(90986222347/5000000000000 : ℚ),(36394488939/2000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(3774365417509/10000000000000 : ℚ),(377436541751/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(929443429/10000000000000 : ℚ),(92944343/1000000000000 : ℚ)⟩, ⟨(239692303/400000000000 : ℚ),(749038447/1250000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-67862511659/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (4764262770487/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(5810360936901/2684000000000000 : ℚ), (13114411657953/12887000000000000 : ℚ), (-11025283355425549/13030000000000000 : ℚ)]
            pairSlope := ![(-6811177065507/104843750000000 : ℚ), (-12458185951959/1610875000000000 : ℚ), (177701064035701/101796875000000 : ℚ)]
            pairLower := ![(-2351/10368 : ℚ), (-65/648 : ℚ), (30961/44416 : ℚ)]
            pairUpper := ![(37/1152 : ℚ), (31/484 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4847322261/2000000000000 : ℚ),(12118305653/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108278699329/5000000000000 : ℚ),(216557398659/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8447992429/500000000000 : ℚ),(168959848581/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(3706873119837/10000000000000 : ℚ),(1853436559919/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(391318543/5000000000000 : ℚ),(782637087/10000000000000 : ℚ)⟩, ⟨(5222998649/10000000000000 : ℚ),(104459973/200000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (7/8 : ℚ)
private def cell1111RightLower : Fin 4 → ℚ := Function.update cell111RightLower 0 (7/8 : ℚ)

private def cell11110Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-614158962593/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (10120336234839/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(763359651561/335000000000000 : ℚ), (-3930788665352937/914086000000000000 : ℚ), (-983684831937157711/978970000000000000 : ℚ)]
          pairSlope := ![(-4180785869727/45800781250000 : ℚ), (-107584222566777/1142607500000000 : ℚ), (2986080157464381/1529640625000000 : ℚ)]
          pairLower := ![(-595/2304 : ℚ), (-1049/4840 : ℚ), (361/480 : ℚ)]
          pairUpper := ![(1015/41472 : ℚ), (-219/4496 : ℚ), (39931/44416 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9031749449/5000000000000 : ℚ),(18063498899/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93706816989/5000000000000 : ℚ),(187413633979/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(258519391871/10000000000000 : ℚ),(2019682749/78125000000 : ℚ)⟩, ⟨(40267192451/2500000000000 : ℚ),(32213753961/2000000000000 : ℚ)⟩, ⟨(231679767437/500000000000 : ℚ),(4633595348741/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(111547509/2500000000000 : ℚ),(446190037/10000000000000 : ℚ)⟩, ⟨(1430665477/5000000000000 : ℚ),(572266191/2000000000000 : ℚ)⟩, ⟨(7502068122481/10000000000000 : ℚ),(3751034061241/5000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-44994553147/16000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (3667954142237/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(7119783106217/3350000000000000 : ℚ), (-9159860298696449/2285215000000000000 : ℚ), (-62686683700619077/61185625000000000 : ℚ)]
          pairSlope := ![(-4884871057047/57250976562500 : ℚ), (-2494879966706413/28565187500000000 : ℚ), (3012851592991791/1529640625000000 : ℚ)]
          pairLower := ![(-595/2304 : ℚ), (-1049/4840 : ℚ), (361/480 : ℚ)]
          pairUpper := ![(1015/41472 : ℚ), (-219/4496 : ℚ), (39931/44416 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3213896653/2000000000000 : ℚ),(8034741633/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(166725188283/10000000000000 : ℚ),(41681297071/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(120799421511/5000000000000 : ℚ),(241598843023/10000000000000 : ℚ)⟩, ⟨(149213407429/10000000000000 : ℚ),(14921340743/1000000000000 : ℚ)⟩, ⟨(4568055822787/10000000000000 : ℚ),(1142013955697/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(185321337/5000000000000 : ℚ),(14825707/400000000000 : ℚ)⟩, ⟨(2460078603/10000000000000 : ℚ),(615019651/2500000000000 : ℚ)⟩, ⟨(3731122816769/5000000000000 : ℚ),(7462245633539/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-259130598528809/200000000000000 : ℚ), (-17/10 : ℚ), (-1961686438667/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (455116426637229/200000000000000 : ℚ), (27/10 : ℚ), (21025575267651/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(74031002876309/14908750000000000 : ℚ), (-3930788665352937/914086000000000000 : ℚ), (-5294841885353/3718750000000 : ℚ)]
          pairSlope := ![(-1108173798729/29118652343750 : ℚ), (-107584222566777/1142607500000000 : ℚ), (9013591885353/3718750000000 : ℚ)]
          pairLower := ![(-2725/13824 : ℚ), (-1049/4840 : ℚ), (841/960 : ℚ)]
          pairUpper := ![(469/5184 : ℚ), (-219/4496 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57696659959/10000000000000 : ℚ),(1442416499/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(8428081974763/10000000000000 : ℚ),(2107020493691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97340626239/2500000000000 : ℚ),(389362504957/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24934950227/2000000000000 : ℚ),(3896085973/312500000000 : ℚ)⟩, ⟨(40267192451/2500000000000 : ℚ),(32213753961/2000000000000 : ℚ)⟩, ⟨(1748867342887/2500000000000 : ℚ),(6995469371549/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(15225487063/10000000000000 : ℚ),(1903185883/1250000000000 : ℚ)⟩, ⟨(1430665477/5000000000000 : ℚ),(572266191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-734207025171/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (7786040086649/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(135419248848283/29817500000000000 : ℚ), (-9159860298696449/2285215000000000000 : ℚ), (-2716626105619/1859375000000 : ℚ)]
          pairSlope := ![(-2054356043571/58237304687500 : ℚ), (-2494879966706413/28565187500000000 : ℚ), (4576001105619/1859375000000 : ℚ)]
          pairLower := ![(-2725/13824 : ℚ), (-1049/4840 : ℚ), (841/960 : ℚ)]
          pairUpper := ![(469/5184 : ℚ), (-219/4496 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52443358939/10000000000000 : ℚ),(2622167947/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(353910913029/10000000000000 : ℚ),(35391091303/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(22990326803/2000000000000 : ℚ),(3592238563/312500000000 : ℚ)⟩, ⟨(149213407429/10000000000000 : ℚ),(14921340743/1000000000000 : ℚ)⟩, ⟨(6949332596253/10000000000000 : ℚ),(3474666298127/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13501952851/10000000000000 : ℚ),(3375488213/2500000000000 : ℚ)⟩, ⟨(2460078603/10000000000000 : ℚ),(615019651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-4839148445599/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (37123630715817/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(463208479415371/109810000000000000 : ℚ), (5247371545746507/4472390000000000000 : ℚ), (-1226748463875695427/1138978000000000000 : ℚ)]
          pairSlope := ![(1364540779503/107236328125000 : ℚ), (9639321887129/3494054687500000 : ℚ), (9058857392294073/4449132812500000 : ℚ)]
          pairLower := ![(-521/4608 : ℚ), (-739/9680 : ℚ), (9743/12480 : ℚ)]
          pairUpper := ![(1573/10368 : ℚ), (99/1124 : ℚ), (10129/11104 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142327895457/10000000000000 : ℚ),(71163947729/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(137494928577/2000000000000 : ℚ),(343737321443/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3474467037/1250000000000 : ℚ),(27795736297/10000000000000 : ℚ)⟩, ⟨(2406669907/2500000000000 : ℚ),(9626679629/10000000000000 : ℚ)⟩, ⟨(256248257461/500000000000 : ℚ),(5124965149221/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(30744050611/5000000000000 : ℚ),(61488101223/10000000000000 : ℚ)⟩, ⟨(3540674423/2500000000000 : ℚ),(14162697693/10000000000000 : ℚ)⟩, ⟨(975315736843/1250000000000 : ℚ),(1560505178949/2000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-1841703572489/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (13979158597041/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(3015876135291/790000000000000 : ℚ), (4632583623628369/4472390000000000000 : ℚ), (-1565468568027145191/1423722500000000000 : ℚ)]
          pairSlope := ![(3616442073/308593750000 : ℚ), (69326123349659/27952437500000000 : ℚ), (36604596270181173/17796531250000000 : ℚ)]
          pairLower := ![(-521/4608 : ℚ), (-739/9680 : ℚ), (9743/12480 : ℚ)]
          pairUpper := ![(1573/10368 : ℚ), (99/1124 : ℚ), (10129/11104 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16443781897/1250000000000 : ℚ),(131550255177/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127083259973/2000000000000 : ℚ),(317708149933/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24925532513/10000000000000 : ℚ),(12462766257/5000000000000 : ℚ)⟩, ⟨(1058095789/1250000000000 : ℚ),(8464766313/10000000000000 : ℚ)⟩, ⟨(79092417163/156250000000 : ℚ),(5061914698433/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3497218653/625000000000 : ℚ),(55955498449/10000000000000 : ℚ)⟩, ⟨(1254265363/1000000000000 : ℚ),(12542653631/10000000000000 : ℚ)⟩, ⟨(7766754443513/10000000000000 : ℚ),(3883377221757/5000000000000 : ℚ)⟩] }
      )
      (.split 0 (13/16 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-9854084392761/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (58091136826617/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1658720444209/1466835937500000 : ℚ), (666961661511387/720790000000000000 : ℚ), (-12443379617491/8553125000000 : ℚ)]
            pairSlope := ![(1971518976909/30559082031250 : ℚ), (276216307128231/49554312500000000 : ℚ), (20996504617491/8553125000000 : ℚ)]
            pairLower := ![(-2863/165888 : ℚ), (-1177/18672 : ℚ), (22223/24960 : ℚ)]
            pairUpper := ![(271/1296 : ℚ), (99/1124 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5796520231/200000000000 : ℚ),(289826011551/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215152358617/2000000000000 : ℚ),(537880896543/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(173746961/10000000000000 : ℚ),(86873481/5000000000000 : ℚ)⟩, ⟨(2869797081/5000000000000 : ℚ),(5739594163/10000000000000 : ℚ)⟩, ⟨(3654070216827/5000000000000 : ℚ),(1461628086731/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(29242437939/2000000000000 : ℚ),(285570683/19531250000 : ℚ)⟩, ⟨(3540674423/2500000000000 : ℚ),(14162697693/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-30400200309/640000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (22164597995331/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(78403953602543/75102000000000000 : ℚ), (83875284569423/102970000000000000 : ℚ), (-1824779828503/1221875000000 : ℚ)]
            pairSlope := ![(72935632197/1222363281250 : ℚ), (176703805322007/35395937500000000 : ℚ), (3046654828503/1221875000000 : ℚ)]
            pairLower := ![(-2863/165888 : ℚ), (-1177/18672 : ℚ), (22223/24960 : ℚ)]
            pairUpper := ![(271/1296 : ℚ), (99/1124 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2714303599/100000000000 : ℚ),(271430359901/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50374086353/500000000000 : ℚ),(1007481727061/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(70914907/5000000000000 : ℚ),(28365963/2000000000000 : ℚ)⟩, ⟨(312421191/625000000000 : ℚ),(4998739057/10000000000000 : ℚ)⟩, ⟨(1816455647451/2500000000000 : ℚ),(1453164517961/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(33801953841/2500000000000 : ℚ),(27041563073/2000000000000 : ℚ)⟩, ⟨(1254265363/1000000000000 : ℚ),(12542653631/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 2 (-11/32 : ℚ)
          (.cell
            { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-4957551964287/200000000000000 : ℚ)]
              slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (7538596516233/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(153832866812311/136190000000000000 : ℚ), (1388335383709681/18670010000000000000 : ℚ), (-1138854293514101/778046875000000 : ℚ)]
              pairSlope := ![(366171398307/33249511718750 : ℚ), (-678872428399143/58343781250000000 : ℚ), (1916901168514101/778046875000000 : ℚ)]
              pairLower := ![(-1631/27648 : ℚ), (-739/9680 : ℚ), (84377/94336 : ℚ)]
              pairUpper := ![(4363/41472 : ℚ), (235/37344 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145810351889/10000000000000 : ℚ),(14581035189/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(698018195947/10000000000000 : ℚ),(174504548987/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(599851379/1250000000000 : ℚ),(4798811033/10000000000000 : ℚ)⟩, ⟨(2406669907/2500000000000 : ℚ),(9626679629/10000000000000 : ℚ)⟩, ⟨(3699524309013/5000000000000 : ℚ),(7399048618027/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1144067461/500000000000 : ℚ),(22881349221/10000000000000 : ℚ)⟩, ⟨(1139953/1000000000000 : ℚ),(11399531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-1887610891051/80000000000000 : ℚ)]
              slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (14199907177907/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(34096281667881/34047500000000000 : ℚ), (1218738857329629/18670010000000000000 : ℚ), (-146148647246903/97255859375000 : ℚ)]
              pairSlope := ![(1318619668851/132998046875000 : ℚ), (-597017451275619/58343781250000000 : ℚ), (243404506621903/97255859375000 : ℚ)]
              pairLower := ![(-1631/27648 : ℚ), (-739/9680 : ℚ), (84377/94336 : ℚ)]
              pairUpper := ![(4363/41472 : ℚ), (235/37344 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134829349359/10000000000000 : ℚ),(1685366867/125000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161362581567/2500000000000 : ℚ),(645450326269/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2082778879/5000000000000 : ℚ),(4165557759/10000000000000 : ℚ)⟩, ⟨(1058095789/1250000000000 : ℚ),(8464766313/10000000000000 : ℚ)⟩, ⟨(7357888666247/10000000000000 : ℚ),(919736083281/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(20444812929/10000000000000 : ℚ),(2044481293/1000000000000 : ℚ)⟩, ⟨(4423839/5000000000000 : ℚ),(8847679/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-1832015444071/40000000000000 : ℚ)]
              slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (55480430570679/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-13337471086701/26137000000000000 : ℚ), (1321314458187863/18473930000000000000 : ℚ), (-215103817489703/145460937500000 : ℚ)]
              pairSlope := ![(3258320673717/63811035156250 : ℚ), (661712239251723/57731031250000000 : ℚ), (360564754989703/145460937500000 : ℚ)]
              pairLower := ![(557/55296 : ℚ), (-119/19360 : ℚ), (170053/188672 : ℚ)]
              pairUpper := ![(869/5184 : ℚ), (353/4668 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(269414035891/10000000000000 : ℚ),(67353508973/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(513707690469/5000000000000 : ℚ),(1027415380939/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(40600931/10000000000000 : ℚ),(10150233/2500000000000 : ℚ)⟩, ⟨(2674683/2500000000000 : ℚ),(10698733/10000000000000 : ℚ)⟩, ⟨(1888458692351/2500000000000 : ℚ),(1510766953881/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(16098592649/2000000000000 : ℚ),(40246481623/5000000000000 : ℚ)⟩, ⟨(938292871/1000000000000 : ℚ),(9382928711/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-3527621340331/80000000000000 : ℚ)]
              slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (21139876782101/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-7632260163777/16335625000000000 : ℚ), (72461823019889/1154620625000000000 : ℚ), (-1104365547872593/727304687500000 : ℚ)]
              pairSlope := ![(5960329978401/127622070312500 : ℚ), (29082372267993/2886551562500000 : ℚ), (1831670235372593/727304687500000 : ℚ)]
              pairLower := ![(557/55296 : ℚ), (-119/19360 : ℚ), (170053/188672 : ℚ)]
              pairUpper := ![(869/5184 : ℚ), (353/4668 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251972952879/10000000000000 : ℚ),(3149661911/125000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(192180698019/2000000000000 : ℚ),(60056468131/625000000000 : ℚ)⟩]
              lowerPowers := ![⟨(16131103/5000000000000 : ℚ),(32262207/10000000000000 : ℚ)⟩, ⟨(8294007/10000000000000 : ℚ),(1036751/1250000000000 : ℚ)⟩, ⟨(751469438891/1000000000000 : ℚ),(7514694388911/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(73616582927/10000000000000 : ℚ),(4601036433/625000000000 : ℚ)⟩, ⟨(8246517967/10000000000000 : ℚ),(515407373/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell11110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector cell1111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11110Data) reserveBounds (by decide +kernel)

private def cell11111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-7/16 : ℚ)
private def cell11111RightLower : Fin 4 → ℚ := Function.update cell1111RightLower 2 (-7/16 : ℚ)

private def cell111110Data : CertificateTree :=
  (.split 0 (15/16 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-16895415271/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (2902302140409/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-11697188066071/1325400000000000 : ℚ), (-74842621141854559/9363815000000000000 : ℚ), (-2007715038225087393/1915866500000000000 : ℚ)]
          pairSlope := ![(-3402789770799/21572265625000 : ℚ), (-5492114082921851/46819075000000000 : ℚ), (599196731843850693/299354140625000000 : ℚ)]
          pairLower := ![(-4129/13824 : ℚ), (-2313/10024 : ℚ), (8569/11104 : ℚ)]
          pairUpper := ![(-1631/27648 : ℚ), (-739/9680 : ℚ), (75347/83328 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2484619891/10000000000000 : ℚ),(621154973/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53746335933/10000000000000 : ℚ),(26873167967/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(382886563343/10000000000000 : ℚ),(23930410209/625000000000 : ℚ)⟩, ⟨(190749475263/10000000000000 : ℚ),(2980460551/156250000000 : ℚ)⟩, ⟨(4967259651047/10000000000000 : ℚ),(620907456381/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(599851379/1250000000000 : ℚ),(4798811033/10000000000000 : ℚ)⟩, ⟨(2406669907/2500000000000 : ℚ),(9626679629/10000000000000 : ℚ)⟩, ⟨(1904945379129/2500000000000 : ℚ),(7619781516517/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-29828646579/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (1013951303563/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-553475354412139/66270000000000000 : ℚ), (-140449843357958297/18727630000000000000 : ℚ), (-5121564492740799469/4789666250000000000 : ℚ)]
          pairSlope := ![(-400806602631/2696533203125 : ℚ), (-6398032370102681/58523843750000000 : ℚ), (604999426616394537/299354140625000000 : ℚ)]
          pairLower := ![(-4129/13824 : ℚ), (-2313/10024 : ℚ), (8569/11104 : ℚ)]
          pairUpper := ![(-1631/27648 : ℚ), (-739/9680 : ℚ), (75347/83328 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2130617611/10000000000000 : ℚ),(532654403/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(720135869/156250000000 : ℚ),(46088695617/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36043809343/1000000000000 : ℚ),(360438093431/10000000000000 : ℚ)⟩, ⟨(8863190523/500000000000 : ℚ),(177263810461/10000000000000 : ℚ)⟩, ⟨(4903310512467/10000000000000 : ℚ),(1225827628117/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2082778879/5000000000000 : ℚ),(4165557759/10000000000000 : ℚ)⟩, ⟨(1058095789/1250000000000 : ℚ),(8464766313/10000000000000 : ℚ)⟩, ⟨(1895379931397/2500000000000 : ℚ),(7581519725589/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-259130598528809/200000000000000 : ℚ), (-17/10 : ℚ), (-103043409937/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (455116426637229/200000000000000 : ℚ), (27/10 : ℚ), (1812133276317/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-90671803738633/198550000000000000 : ℚ), (-74842621141854559/9363815000000000000 : ℚ), (-572382898310989/396093750000000 : ℚ)]
          pairSlope := ![(-2253015952317/24237060546875 : ℚ), (-5492114082921851/46819075000000000 : ℚ), (968476648310989/396093750000000 : ℚ)]
          pairLower := ![(-20263/82944 : ℚ), (-2313/10024 : ℚ), (19673/22208 : ℚ)]
          pairUpper := ![(-17/3456 : ℚ), (-739/9680 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3788360659/2500000000000 : ℚ),(15153442637/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(8428081974763/10000000000000 : ℚ),(2107020493691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(167790118177/10000000000000 : ℚ),(83895059089/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3476968067/156250000000 : ℚ),(222525956289/10000000000000 : ℚ)⟩, ⟨(190749475263/10000000000000 : ℚ),(2980460551/156250000000 : ℚ)⟩, ⟨(901125126689/1250000000000 : ℚ),(7209001013513/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(732779/1250000000000 : ℚ),(5862233/10000000000000 : ℚ)⟩, ⟨(2406669907/2500000000000 : ℚ),(9626679629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-188116370747/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (3273228374119/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-42260935775991/99275000000000000 : ℚ), (-140449843357958297/18727630000000000000 : ℚ), (-587496967171259/396093750000000 : ℚ)]
          pairSlope := ![(-16797792865959/193896484375000 : ℚ), (-6398032370102681/58523843750000000 : ℚ), (983590717171259/396093750000000 : ℚ)]
          pairLower := ![(-20263/82944 : ℚ), (-2313/10024 : ℚ), (19673/22208 : ℚ)]
          pairUpper := ![(-17/3456 : ℚ), (-739/9680 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13436883623/10000000000000 : ℚ),(1679610453/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74391553957/5000000000000 : ℚ),(29756621583/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(51846163271/2500000000000 : ℚ),(41476930617/2000000000000 : ℚ)⟩, ⟨(8863190523/500000000000 : ℚ),(177263810461/10000000000000 : ℚ)⟩, ⟨(3582722309551/5000000000000 : ℚ),(7165444619103/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(898849/2000000000000 : ℚ),(2247123/5000000000000 : ℚ)⟩, ⟨(1058095789/1250000000000 : ℚ),(8464766313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-31984829751/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (314918441811/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-563768768334409/59410000000000000 : ℚ), (-5235550837316647/503698000000000000 : ℚ), (-1731912622503941/1409687500000000 : ℚ)]
        pairSlope := ![(-21705239813301/116035156250000 : ℚ), (-420020546068431/3148112500000000 : ℚ), (3141600122503941/1409687500000000 : ℚ)]
        pairLower := ![(-293/864 : ℚ), (-79/324 : ℚ), (16321/20832 : ℚ)]
        pairUpper := ![(-1091/20736 : ℚ), (-1779/20048 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188146057/2000000000000 : ℚ),(470365143/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14579557491/5000000000000 : ℚ),(29159114983/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(269727653717/5000000000000 : ℚ),(107891061487/2000000000000 : ℚ)⟩, ⟨(55342863671/2500000000000 : ℚ),(44274290937/2000000000000 : ℚ)⟩, ⟨(323387085013/625000000000 : ℚ),(5174193360209/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(110108131/312500000000 : ℚ),(3523460193/10000000000000 : ℚ)⟩, ⟨(7225255667/5000000000000 : ℚ),(2890102267/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-2218491133/16000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (21611830361/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-268091696092113/29705000000000000 : ℚ), (-986278574829049/100739600000000000 : ℚ), (-354552740820091/281937500000000 : ℚ)]
        pairSlope := ![(-20574827944173/116035156250000 : ℚ), (-19637527509244197/157405625000000000 : ℚ), (636490240820091/281937500000000 : ℚ)]
        pairLower := ![(-293/864 : ℚ), (-79/324 : ℚ), (16321/20832 : ℚ)]
        pairUpper := ![(-1091/20736 : ℚ), (-1779/20048 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39615913/500000000000 : ℚ),(792318261/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24558898137/10000000000000 : ℚ),(12279449069/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(102212299729/2000000000000 : ℚ),(255530749323/5000000000000 : ℚ)⟩, ⟨(103144417441/5000000000000 : ℚ),(206288834883/10000000000000 : ℚ)⟩, ⟨(2555721041397/5000000000000 : ℚ),(1022288416559/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3041055579/10000000000000 : ℚ),(152052779/500000000000 : ℚ)⟩, ⟨(12802313553/10000000000000 : ℚ),(6401156777/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell111110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1111RightLower) (realVector cell11111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111110Data) reserveBounds (by decide +kernel)

private def cell111111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (15/16 : ℚ)
private def cell111111RightLower : Fin 4 → ℚ := Function.update cell11111RightLower 0 (15/16 : ℚ)

private def cell1111110Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-30078619818607/40000000000000 : ℚ), (-17/10 : ℚ), (-1489651507889/200000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (64621468703439/40000000000000 : ℚ), (27/10 : ℚ), (3535972394877/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(6570996551317/17574000000000000 : ℚ), (-682125570547/6411145600000000 : ℚ), (-71910348929907040479/65013530000000000000 : ℚ)]
          pairSlope := ![(-525105926937/14301757812500 : ℚ), (-1094631654013513/62608843750000000 : ℚ), (131262572763985971/63489775390625000 : ℚ)]
          pairLower := ![(-4115/27648 : ℚ), (-1779/20048 : ℚ), (17723/22208 : ℚ)]
          pairUpper := ![(557/55296 : ℚ), (-119/19360 : ℚ), (151735/166656 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(4423326443911/10000000000000 : ℚ),(552915805489/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21906639821/5000000000000 : ℚ),(43813279643/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(747933665549/1250000000000 : ℚ),(5983469324393/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(327404851377/10000000000000 : ℚ),(163702425689/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14596425981/2500000000000 : ℚ),(2335428157/400000000000 : ℚ)⟩, ⟨(7225255667/5000000000000 : ℚ),(2890102267/2000000000000 : ℚ)⟩, ⟨(679806076933/1250000000000 : ℚ),(1087689723093/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(40600931/10000000000000 : ℚ),(10150233/2500000000000 : ℚ)⟩, ⟨(2674683/2500000000000 : ℚ),(10698733/10000000000000 : ℚ)⟩, ⟨(1940684823109/2500000000000 : ℚ),(7762739292437/10000000000000 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-60998172466809/80000000000000 : ℚ), (-7/4 : ℚ), (-110940425573/16000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (129662844813359/80000000000000 : ℚ), (11/4 : ℚ), (6513791060843/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2983182085679/8787000000000000 : ℚ), (-945530484207779/10017415000000000000 : ℚ), (-73445807551848553731/65013530000000000000 : ℚ)]
          pairSlope := ![(-477441643797/14301757812500 : ℚ), (-969869842713849/62608843750000000 : ℚ), (265312443016147359/126979550781250000 : ℚ)]
          pairLower := ![(-4115/27648 : ℚ), (-1779/20048 : ℚ), (17723/22208 : ℚ)]
          pairUpper := ![(557/55296 : ℚ), (-119/19360 : ℚ), (151735/166656 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(272313269941/625000000000 : ℚ),(4357012319057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(495269757/125000000000 : ℚ),(39621580561/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(2946882836667/5000000000000 : ℚ),(1178753134667/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18505088241/625000000000 : ℚ),(296081411857/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(53081333739/10000000000000 : ℚ),(2654066687/500000000000 : ℚ)⟩, ⟨(12802313553/10000000000000 : ℚ),(6401156777/5000000000000 : ℚ)⟩, ⟨(1344362617547/2500000000000 : ℚ),(5377450470189/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(16131103/5000000000000 : ℚ),(32262207/10000000000000 : ℚ)⟩, ⟨(8294007/10000000000000 : ℚ),(1036751/1250000000000 : ℚ)⟩, ⟨(3863209371741/5000000000000 : ℚ),(7726418743483/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-3960032666877/200000000000000 : ℚ)]
          slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (32721144150303/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(881246878391/910000000000000 : ℚ), (71701383134559/495968750000000000 : ℚ), (-34807709150534585939/30504550000000000000 : ℚ)]
          pairSlope := ![(129703059/111083984375 : ℚ), (440085483024803/61996093750000000 : ℚ), (31387986028265433/14894799804687500 : ℚ)]
          pairLower := ![(-4087/55296 : ℚ), (-711/40096 : ℚ), (36031/44416 : ℚ)]
          pairUpper := ![(547/6912 : ℚ), (31/484 : ℚ), (19097/20832 : ℚ)]
          anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3639735907/312500000000 : ℚ),(4658861961/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(302973556947/5000000000000 : ℚ),(121189422779/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(275657307/312500000000 : ℚ),(352841353/400000000000 : ℚ)⟩, ⟨(186928313/10000000000000 : ℚ),(93464157/5000000000000 : ℚ)⟩, ⟨(568420264353/1000000000000 : ℚ),(5684202643531/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2652013437/2500000000000 : ℚ),(10608053749/10000000000000 : ℚ)⟩, ⟨(239692303/400000000000 : ℚ),(749038447/1250000000000 : ℚ)⟩, ⟨(3953687080877/5000000000000 : ℚ),(1581474832351/2000000000000 : ℚ)⟩] }
        { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-300308164329/16000000000000 : ℚ)]
          slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (12275711087057/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6006483955007/7052500000000000 : ℚ), (4210342411637/33625000000000000 : ℚ), (-35570950463218572549/30504550000000000000 : ℚ)]
          pairSlope := ![(14405926761/13774414062500 : ℚ), (13028958519577/2101562500000000 : ℚ), (507820479808158363/238316796875000000 : ℚ)]
          pairLower := ![(-4087/55296 : ℚ), (-711/40096 : ℚ), (36031/44416 : ℚ)]
          pairUpper := ![(547/6912 : ℚ), (31/484 : ℚ), (19097/20832 : ℚ)]
          anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10725291583/1000000000000 : ℚ),(107252915831/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(557986867593/10000000000000 : ℚ),(278993433797/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3871908073/5000000000000 : ℚ),(7743816147/10000000000000 : ℚ)⟩, ⟨(76398269/5000000000000 : ℚ),(152796539/10000000000000 : ℚ)⟩, ⟨(5625050112149/10000000000000 : ℚ),(112501002243/200000000000 : ℚ)⟩]
          upperPowers := ![⟨(373778987/400000000000 : ℚ),(2336118669/2500000000000 : ℚ)⟩, ⟨(5222998649/10000000000000 : ℚ),(104459973/200000000000 : ℚ)⟩, ⟨(984133490591/1250000000000 : ℚ),(7873067924729/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-603965488477/40000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (27587388823281/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(290890653988793/267650000000000000 : ℚ), (-682125570547/6411145600000000 : ℚ), (-258195868249373/175195312500000 : ℚ)]
          pairSlope := ![(-1229632529553/130688476562500 : ℚ), (-1094631654013513/62608843750000000 : ℚ), (433391180749373/175195312500000 : ℚ)]
          pairLower := ![(-16709/165888 : ℚ), (-1779/20048 : ℚ), (39931/44416 : ℚ)]
          pairUpper := ![(419/6912 : ℚ), (-119/19360 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44409227093/5000000000000 : ℚ),(88818454187/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(510877570801/10000000000000 : ℚ),(255438785401/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(20345380533/10000000000000 : ℚ),(10172690267/5000000000000 : ℚ)⟩, ⟨(7225255667/5000000000000 : ℚ),(2890102267/2000000000000 : ℚ)⟩, ⟨(7502068122481/10000000000000 : ℚ),(3751034061241/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(258236601/500000000000 : ℚ),(5164732021/10000000000000 : ℚ)⟩, ⟨(2674683/2500000000000 : ℚ),(10698733/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-1139306472763/80000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (10297903923879/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(16088832977077/16728125000000000 : ℚ), (-945530484207779/10017415000000000000 : ℚ), (-530210140161967/350390625000000 : ℚ)]
          pairSlope := ![(-1105657265457/130688476562500 : ℚ), (-969869842713849/62608843750000000 : ℚ), (880600765161967/350390625000000 : ℚ)]
          pairLower := ![(-16709/165888 : ℚ), (-1779/20048 : ℚ), (39931/44416 : ℚ)]
          pairUpper := ![(419/6912 : ℚ), (-119/19360 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81379033767/10000000000000 : ℚ),(10172379221/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234043270997/5000000000000 : ℚ),(93617308399/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2267423297/1250000000000 : ℚ),(18139386377/10000000000000 : ℚ)⟩, ⟨(12802313553/10000000000000 : ℚ),(6401156777/5000000000000 : ℚ)⟩, ⟨(3731122816769/5000000000000 : ℚ),(7462245633539/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4489296679/10000000000000 : ℚ),(112232417/250000000000 : ℚ)⟩, ⟨(8294007/10000000000000 : ℚ),(1036751/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-6395094012437/200000000000000 : ℚ)]
          slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (44247091967217/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(48512400615407/64321250000000000 : ℚ), (71701383134559/495968750000000000 : ℚ), (-487436088396313/327539062500000 : ℚ)]
          pairSlope := ![(1484873417304/62813720703125 : ℚ), (440085483024803/61996093750000000 : ℚ), (814975150896313/327539062500000 : ℚ)]
          pairLower := ![(-9601/331776 : ℚ), (-711/40096 : ℚ), (80447/88832 : ℚ)]
          pairUpper := ![(109/864 : ℚ), (31/484 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47022750091/2500000000000 : ℚ),(37618200073/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163878118397/2000000000000 : ℚ),(409695295993/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(701411783/10000000000000 : ℚ),(87676473/1250000000000 : ℚ)⟩, ⟨(186928313/10000000000000 : ℚ),(93464157/5000000000000 : ℚ)⟩, ⟨(382568422061/500000000000 : ℚ),(7651368441221/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(37364952951/10000000000000 : ℚ),(4670619119/1250000000000 : ℚ)⟩, ⟨(239692303/400000000000 : ℚ),(749038447/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-2446470053661/80000000000000 : ℚ)]
          slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (16747789981637/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(8701425940393/12864250000000000 : ℚ), (4210342411637/33625000000000000 : ℚ), (-250282792835573/163769531250000 : ℚ)]
          pairSlope := ![(2681355222657/125627441406250 : ℚ), (13028958519577/2101562500000000 : ℚ), (414052324085573/163769531250000 : ℚ)]
          pairLower := ![(-9601/331776 : ℚ), (-711/40096 : ℚ), (80447/88832 : ℚ)]
          pairUpper := ![(109/864 : ℚ), (31/484 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87373930487/5000000000000 : ℚ),(6989914439/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(761263180983/10000000000000 : ℚ),(95157897623/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(293776219/5000000000000 : ℚ),(587552439/10000000000000 : ℚ)⟩, ⟨(76398269/5000000000000 : ℚ),(152796539/10000000000000 : ℚ)⟩, ⟨(7613531273281/10000000000000 : ℚ),(3806765636641/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6738140667/2000000000000 : ℚ),(4211337917/1250000000000 : ℚ)⟩, ⟨(5222998649/10000000000000 : ℚ),(104459973/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1111110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11111RightLower) (realVector cell111111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1111110Data) reserveBounds (by decide +kernel)

private def cell1111111Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-30078619818607/40000000000000 : ℚ), (-17/10 : ℚ), (-743532264503/200000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (64621468703439/40000000000000 : ℚ), (27/10 : ℚ), (2282948818407/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-959768112738663/516470000000000000 : ℚ), (-1097794916066901/2681890000000000000 : ℚ), (-101711072329024557/89637500000000000 : ℚ)]
          pairSlope := ![(-8402823466191/126091308593750 : ℚ), (-2022999399702981/83809062500000000 : ℚ), (1470745910564637/700292968750000 : ℚ)]
          pairLower := ![(-319/1728 : ℚ), (-65/648 : ℚ), (33683/41664 : ℚ)]
          pairUpper := ![(-9601/331776 : ℚ), (-711/40096 : ℚ), (469/512 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(4423326443911/10000000000000 : ℚ),(552915805489/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21868596013/10000000000000 : ℚ),(10934298007/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(747933665549/1250000000000 : ℚ),(5983469324393/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52846037463/2500000000000 : ℚ),(211384149853/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(52219986547/5000000000000 : ℚ),(20887994619/2000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(5631893937867/10000000000000 : ℚ),(1407973484467/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(701411783/10000000000000 : ℚ),(87676473/1250000000000 : ℚ)⟩, ⟨(186928313/10000000000000 : ℚ),(93464157/5000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-60998172466809/80000000000000 : ℚ), (-7/4 : ℚ), (-54665881709/16000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (129662844813359/80000000000000 : ℚ), (11/4 : ℚ), (4151762716651/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-885514073384921/516470000000000000 : ℚ), (-49153339186121/134094500000000000 : ℚ), (-83144751475033711/71710000000000000 : ℚ)]
          pairSlope := ![(-3863379383937/63045654296875 : ℚ), (-1804681510273593/83809062500000000 : ℚ), (74351922826671/35014648437500 : ℚ)]
          pairLower := ![(-319/1728 : ℚ), (-65/648 : ℚ), (33683/41664 : ℚ)]
          pairUpper := ![(-9601/331776 : ℚ), (-711/40096 : ℚ), (469/512 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(272313269941/625000000000 : ℚ),(4357012319057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(976176459/500000000000 : ℚ),(19523529181/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(2946882836667/5000000000000 : ℚ),(1178753134667/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2358956089/125000000000 : ℚ),(188716487121/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11997454499/1250000000000 : ℚ),(95979635993/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(2786165831357/5000000000000 : ℚ),(1114466332543/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(293776219/5000000000000 : ℚ),(587552439/10000000000000 : ℚ)⟩, ⟨(76398269/5000000000000 : ℚ),(152796539/10000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-515039318859/40000000000000 : ℚ)]
          slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (24955025624289/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(25974798769753/31145000000000000 : ℚ), (113715107486319/664345000000000000 : ℚ), (-24565266098976547/21027500000000000 : ℚ)]
          pairSlope := ![(-896649838533/60830078125000 : ℚ), (301181539015287/83043125000000000 : ℚ), (1404963408389499/657109375000000 : ℚ)]
          pairLower := ![(-371/3456 : ℚ), (-37/1296 : ℚ), (68407/83328 : ℚ)]
          pairUpper := ![(1777/41472 : ℚ), (267/5012 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75741076301/10000000000000 : ℚ),(37870538151/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(462130104153/10000000000000 : ℚ),(231065052077/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(24163535281/10000000000000 : ℚ),(12081767641/5000000000000 : ℚ)⟩, ⟨(67625603/1000000000000 : ℚ),(676256031/10000000000000 : ℚ)⟩, ⟨(45859140843/78125000000 : ℚ),(1173994005581/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(404806619/2000000000000 : ℚ),(253004137/1250000000000 : ℚ)⟩, ⟨(3643766489/10000000000000 : ℚ),(364376649/1000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-968696807747/80000000000000 : ℚ)]
          slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (9287852328227/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4610286153999/6229000000000000 : ℚ), (48715720276769/332172500000000000 : ℚ), (-50229295290983571/42055000000000000 : ℚ)]
          pairSlope := ![(-402634766223/30415039062500 : ℚ), (261927982716813/83043125000000000 : ℚ), (177657970848981/82138671875000 : ℚ)]
          pairLower := ![(-371/3456 : ℚ), (-37/1296 : ℚ), (68407/83328 : ℚ)]
          pairUpper := ![(1777/41472 : ℚ), (267/5012 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69192629123/10000000000000 : ℚ),(17298157281/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105543776457/2500000000000 : ℚ),(422175105829/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(864490997/400000000000 : ℚ),(10806137463/5000000000000 : ℚ)⟩, ⟨(283048587/5000000000000 : ℚ),(22643887/400000000000 : ℚ)⟩, ⟨(5812344712453/10000000000000 : ℚ),(2906172356227/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1729076593/10000000000000 : ℚ),(864538297/5000000000000 : ℚ)⟩, ⟨(629369283/2000000000000 : ℚ),(196677901/625000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-1644666451181/200000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (18816924100977/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1009655097337/1878000000000000 : ℚ), (-1097794916066901/2681890000000000000 : ℚ), (-926006607747433/623515625000000 : ℚ)]
          pairSlope := ![(-349188835221/10698242187500 : ℚ), (-2022999399702981/83809062500000000 : ℚ), (1549522232747433/623515625000000 : ℚ)]
          pairLower := ![(-1477/10368 : ℚ), (-65/648 : ℚ), (75347/83328 : ℚ)]
          pairUpper := ![(665/41472 : ℚ), (-711/40096 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1209313567/250000000000 : ℚ),(48372542681/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13938462297/400000000000 : ℚ),(174230778713/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25937067523/5000000000000 : ℚ),(51874135047/10000000000000 : ℚ)⟩, ⟨(2011933153/1000000000000 : ℚ),(20119331531/10000000000000 : ℚ)⟩, ⟨(1904945379129/2500000000000 : ℚ),(7619781516517/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(71227877/5000000000000 : ℚ),(28491151/2000000000000 : ℚ)⟩, ⟨(186928313/10000000000000 : ℚ),(93464157/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-613548861167/80000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (1389087975759/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4568313072611/9390000000000000 : ℚ), (-49153339186121/134094500000000000 : ℚ), (-950915033641561/623515625000000 : ℚ)]
          pairSlope := ![(-12674426913/427929687500 : ℚ), (-1804681510273593/83809062500000000 : ℚ), (1574430658641561/623515625000000 : ℚ)]
          pairLower := ![(-1477/10368 : ℚ), (-65/648 : ℚ), (75347/83328 : ℚ)]
          pairUpper := ![(665/41472 : ℚ), (-711/40096 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43824918653/10000000000000 : ℚ),(21912459327/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4932840823/156250000000 : ℚ),(315701812673/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5882272731/1250000000000 : ℚ),(47058181849/10000000000000 : ℚ)⟩, ⟨(17934136239/10000000000000 : ℚ),(224176703/125000000000 : ℚ)⟩, ⟨(1895379931397/2500000000000 : ℚ),(7581519725589/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(28964987/2500000000000 : ℚ),(115859949/10000000000000 : ℚ)⟩, ⟨(76398269/5000000000000 : ℚ),(152796539/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (31/32 : ℚ)
        (.split 3 (15/16 : ℚ)
          (.cell
            { offset := ![(-12806419085709/200000000000000 : ℚ), (-239591930504953/200000000000000 : ℚ), (-17/10 : ℚ), (-840902060583/40000000000000 : ℚ)]
              slope := ![(-68512359690477/200000000000000 : ℚ), (433197377274987/200000000000000 : ℚ), (27/10 : ℚ), (6795780329763/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(34402100330621/82730000000000000 : ℚ), (5381259213797679/39095495000000000000 : ℚ), (-36521884906885763133/25773797500000000000 : ℚ)]
              pairSlope := ![(27914430249/10098876953125 : ℚ), (2599924036834999/610867109375000000 : ℚ), (970129427973669411/402715585937500000 : ℚ)]
              pairLower := ![(-10715/221184 : ℚ), (-1895/81568 : ℚ), (151735/166656 : ℚ)]
              pairUpper := ![(1763/27648 : ℚ), (267/5012 : ℚ), (77321/80576 : ℚ)]
              anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(3523410742719/5000000000000 : ℚ),(7046821485439/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(123662067731/10000000000000 : ℚ),(30915516933/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(200554341331/250000000000 : ℚ),(8022173653241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(314619459711/5000000000000 : ℚ),(629238919423/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2819316691/10000000000000 : ℚ),(704829173/2500000000000 : ℚ)⟩, ⟨(387651421/10000000000000 : ℚ),(193825711/5000000000000 : ℚ)⟩, ⟨(1940684823109/2500000000000 : ℚ),(7762739292437/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1480230013/2500000000000 : ℚ),(5920920053/10000000000000 : ℚ)⟩, ⟨(3643766489/10000000000000 : ℚ),(364376649/1000000000000 : ℚ)⟩, ⟨(1789277671843/2000000000000 : ℚ),(559149272451/625000000000 : ℚ)⟩] }
            { offset := ![(-992511403959/16000000000000 : ℚ), (-98018119460587/80000000000000 : ℚ), (-7/4 : ℚ), (-1596009918731/80000000000000 : ℚ)]
              slope := ![(-26267970991889/80000000000000 : ℚ), (1402780716403/640000000000 : ℚ), (11/4 : ℚ), (2552344541109/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(29821185782817/82730000000000000 : ℚ), (18009157840667/152716777343750000 : ℚ), (-149880398431000624753/103095190000000000000 : ℚ)]
              pairSlope := ![(24627047328/10098876953125 : ℚ), (902489372993789/244346843750000000 : ℚ), (492397846851584919/201357792968750000 : ℚ)]
              pairLower := ![(-10715/221184 : ℚ), (-1895/81568 : ℚ), (151735/166656 : ℚ)]
              pairUpper := ![(1763/27648 : ℚ), (267/5012 : ℚ), (77321/80576 : ℚ)]
              anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(7001294247183/10000000000000 : ℚ),(437580890449/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114000708479/10000000000000 : ℚ),(178126107/15625000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(3985172489781/5000000000000 : ℚ),(7970344979563/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(580078304797/10000000000000 : ℚ),(290039152399/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(151455763/625000000000 : ℚ),(2423292209/10000000000000 : ℚ)⟩, ⟨(64235609/2000000000000 : ℚ),(160589023/5000000000000 : ℚ)⟩, ⟨(3863209371741/5000000000000 : ℚ),(7726418743483/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(12899077/25000000000 : ℚ),(5159630801/10000000000000 : ℚ)⟩, ⟨(629369283/2000000000000 : ℚ),(196677901/625000000000 : ℚ)⟩, ⟨(1115995254083/1250000000000 : ℚ),(1785592406533/2000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-12806419085709/200000000000000 : ℚ), (-304065357659317/200000000000000 : ℚ), (-17/10 : ℚ), (-5262423147593/200000000000000 : ℚ)]
              slope := ![(-68512359690477/200000000000000 : ℚ), (503325790065153/200000000000000 : ℚ), (27/10 : ℚ), (39136281024951/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(20384383910127/57185000000000000 : ℚ), (5381259213797679/39095495000000000000 : ℚ), (-116449306552919/72856445312500 : ℚ)]
              pairSlope := ![(151214042916/13961181640625 : ℚ), (2599924036834999/610867109375000000 : ℚ), (189305751865419/72856445312500 : ℚ)]
              pairLower := ![(-4033/147456 : ℚ), (-1895/81568 : ℚ), (318391/333312 : ℚ)]
              pairUpper := ![(439/5184 : ℚ), (267/5012 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(2235774688671/2500000000000 : ℚ),(1788619750937/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77388575699/5000000000000 : ℚ),(154777151399/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(9320847964169/10000000000000 : ℚ),(932084796417/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(362372972453/5000000000000 : ℚ),(724745944907/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(602292683/10000000000000 : ℚ),(150573171/2500000000000 : ℚ)⟩, ⟨(387651421/10000000000000 : ℚ),(193825711/5000000000000 : ℚ)⟩, ⟨(8836831017723/10000000000000 : ℚ),(2209207754431/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(12736752917/10000000000000 : ℚ),(6368376459/5000000000000 : ℚ)⟩, ⟨(3643766489/10000000000000 : ℚ),(364376649/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-992511403959/16000000000000 : ℚ), (-124944657904987/80000000000000 : ℚ), (-7/4 : ℚ), (-2005907664779/80000000000000 : ℚ)]
              slope := ![(-26267970991889/80000000000000 : ℚ), (204634914815199/80000000000000 : ℚ), (11/4 : ℚ), (14759937811399/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(465160416891289/1486810000000000000 : ℚ), (18009157840667/152716777343750000 : ℚ), (-239477834440363/145712890625000 : ℚ)]
              pairSlope := ![(1742240830212/181495361328125 : ℚ), (902489372993789/244346843750000000 : ℚ), (385190725065363/145712890625000 : ℚ)]
              pairLower := ![(-4033/147456 : ℚ), (-1895/81568 : ℚ), (318391/333312 : ℚ)]
              pairUpper := ![(439/5184 : ℚ), (267/5012 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(8924618421783/10000000000000 : ℚ),(1115577302723/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143279118911/10000000000000 : ℚ),(2238736233/156250000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(4650793518527/5000000000000 : ℚ),(1860317407411/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(335453132077/5000000000000 : ℚ),(134181252831/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(251550903/5000000000000 : ℚ),(503101807/10000000000000 : ℚ)⟩, ⟨(64235609/2000000000000 : ℚ),(160589023/5000000000000 : ℚ)⟩, ⟨(8816618356173/10000000000000 : ℚ),(4408309178087/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(703604677/625000000000 : ℚ),(11257674833/10000000000000 : ℚ)⟩, ⟨(629369283/2000000000000 : ℚ),(196677901/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.split 3 (15/16 : ℚ)
          (.cell
            { offset := ![(-12806419085709/200000000000000 : ℚ), (-239591930504953/200000000000000 : ℚ), (-17/10 : ℚ), (-3353379742429/200000000000000 : ℚ)]
              slope := ![(-68512359690477/200000000000000 : ℚ), (433197377274987/200000000000000 : ℚ), (27/10 : ℚ), (5893714894761/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(76686126514963/186250000000000000 : ℚ), (369237730151569/2533970000000000000 : ℚ), (-54884758386733877/38507500000000000 : ℚ)]
              pairSlope := ![(-97426384794/22735595703125 : ℚ), (216594526132503/79186562500000000 : ℚ), (1454707916655677/601679687500000 : ℚ)]
              pairLower := ![(-1409/20736 : ℚ), (-37/1296 : ℚ), (294311/322304 : ℚ)]
              pairUpper := ![(817/18432 : ℚ), (491/10196 : ℚ), (123/128 : ℚ)]
              anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(3523410742719/5000000000000 : ℚ),(7046821485439/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6164300997/625000000000 : ℚ),(98628815953/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(200554341331/250000000000 : ℚ),(8022173653241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(545714342107/10000000000000 : ℚ),(136428585527/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3514570249/5000000000000 : ℚ),(7029140499/10000000000000 : ℚ)⟩, ⟨(67625603/1000000000000 : ℚ),(676256031/10000000000000 : ℚ)⟩, ⟨(3912282089587/5000000000000 : ℚ),(312982567167/400000000000 : ℚ)⟩]
              upperPowers := ![⟨(1108980501/5000000000000 : ℚ),(2217961003/10000000000000 : ℚ)⟩, ⟨(693584701/2500000000000 : ℚ),(554867761/2000000000000 : ℚ)⟩, ⟨(8980011293277/10000000000000 : ℚ),(4490005646639/5000000000000 : ℚ)⟩] }
            { offset := ![(-992511403959/16000000000000 : ℚ), (-98018119460587/80000000000000 : ℚ), (-7/4 : ℚ), (-1267604515783/80000000000000 : ℚ)]
              slope := ![(-26267970991889/80000000000000 : ℚ), (1402780716403/640000000000 : ℚ), (11/4 : ℚ), (11021481377533/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(4161054938241/11640625000000000 : ℚ), (31489185837943/253397000000000000 : ℚ), (-28157877078631137/19253750000000000 : ℚ)]
              pairSlope := ![(-171999300231/45471191406250 : ℚ), (75064903430283/31674625000000000 : ℚ), (1476857042154119/601679687500000 : ℚ)]
              pairLower := ![(-1409/20736 : ℚ), (-37/1296 : ℚ), (294311/322304 : ℚ)]
              pairUpper := ![(817/18432 : ℚ), (491/10196 : ℚ), (123/128 : ℚ)]
              anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(7001294247183/10000000000000 : ℚ),(437580890449/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90543179697/10000000000000 : ℚ),(45271589849/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(3985172489781/5000000000000 : ℚ),(7970344979563/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(500976426251/10000000000000 : ℚ),(125244106563/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(49158827/80000000000 : ℚ),(48006667/78125000000 : ℚ)⟩, ⟨(283048587/5000000000000 : ℚ),(22643887/400000000000 : ℚ)⟩, ⟨(121704664381/156250000000 : ℚ),(1557819704077/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1897957073/10000000000000 : ℚ),(948978537/5000000000000 : ℚ)⟩, ⟨(2383922209/10000000000000 : ℚ),(238392221/1000000000000 : ℚ)⟩, ⟨(358485530717/400000000000 : ℚ),(4481069133963/5000000000000 : ℚ)⟩] }
          )
          (.split 2 (-19/64 : ℚ)
            (.cell
              { offset := ![(-15722746494511/200000000000000 : ℚ), (-303439064631911/200000000000000 : ℚ), (-17/10 : ℚ), (-137014164951/8000000000000 : ℚ)]
                slope := ![(-77959557940977/200000000000000 : ℚ), (100534558743441/40000000000000 : ℚ), (27/10 : ℚ), (5973048400167/40000000000000 : ℚ)]
                radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
                pairOffset := ![(36226144189/245000000000000 : ℚ), (138570448372567/5419250000000000000 : ℚ), (-437759572107913/273369140625000 : ℚ)]
                pairSlope := ![(-18842030649/6938476562500 : ℚ), (-124734308779701/84675781250000000 : ℚ), (711128712732913/273369140625000 : ℚ)]
                pairLower := ![(-667/13824 : ℚ), (-37/1296 : ℚ), (616615/644608 : ℚ)]
                pairUpper := ![(1595/55296 : ℚ), (2033/163136 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(356987134861/400000000000 : ℚ),(4462339185763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100745709521/10000000000000 : ℚ),(50372854761/5000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(9308755439207/10000000000000 : ℚ),(1163594429901/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(138265009263/2500000000000 : ℚ),(553060037053/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(2788872717/10000000000000 : ℚ),(1394436359/5000000000000 : ℚ)⟩, ⟨(67625603/1000000000000 : ℚ),(676256031/10000000000000 : ℚ)⟩, ⟨(1774065540037/2000000000000 : ℚ),(4435163850093/5000000000000 : ℚ)⟩]
                upperPowers := ![⟨(173828439/2500000000000 : ℚ),(695313757/10000000000000 : ℚ)⟩, ⟨(72125101/10000000000000 : ℚ),(36062551/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-6115841549969/80000000000000 : ℚ), (-24936508932039/16000000000000 : ℚ), (-7/4 : ℚ), (-259064142209/16000000000000 : ℚ)]
                slope := ![(-30003849833903/80000000000000 : ℚ), (204361625821551/80000000000000 : ℚ), (11/4 : ℚ), (11174231725547/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(23173945213/183750000000000 : ℚ), (23014646176243/1083850000000000000 : ℚ), (-900282661827487/546738281250000 : ℚ)]
                pairSlope := ![(-8164316763/3469238281250 : ℚ), (-20984361398829/16935156250000000 : ℚ), (1447020943077487/546738281250000 : ℚ)]
                pairLower := ![(-667/13824 : ℚ), (-37/1296 : ℚ), (616615/644608 : ℚ)]
                pairUpper := ![(1595/55296 : ℚ), (2033/163136 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1781179209431/2000000000000 : ℚ),(2226474011789/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9252290793/1000000000000 : ℚ),(92522907931/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(928916481007/1000000000000 : ℚ),(9289164810071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31744976493/625000000000 : ℚ),(507919623889/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(479328547/2000000000000 : ℚ),(149790171/625000000000 : ℚ)⟩, ⟨(283048587/5000000000000 : ℚ),(22643887/400000000000 : ℚ)⟩, ⟨(4425329252153/5000000000000 : ℚ),(8850658504307/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(582350121/10000000000000 : ℚ),(291175061/5000000000000 : ℚ)⟩, ⟨(57924969/10000000000000 : ℚ),(5792497/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
            (.cell
              { offset := ![(-10256418154619/200000000000000 : ℚ), (-304692463961011/200000000000000 : ℚ), (-17/10 : ℚ), (-5106597980459/200000000000000 : ℚ)]
                slope := ![(-59573413684377/200000000000000 : ℚ), (503979135435729/200000000000000 : ℚ), (27/10 : ℚ), (38402571590181/200000000000000 : ℚ)]
                radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
                pairOffset := ![(598308437/6150000000000 : ℚ), (-1031102680343/21578960000000000 : ℚ), (-35282315605098/21986083984375 : ℚ)]
                pairSlope := ![(53152062579/6806640625000 : ℚ), (113852261029581/16858562500000000 : ℚ), (57268399589473/21986083984375 : ℚ)]
                pairLower := ![(-323/27648 : ℚ), (19/2592 : ℚ), (1235183/1289216 : ℚ)]
                pairUpper := ![(221/3456 : ℚ), (491/10196 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(358461722307/400000000000 : ℚ),(2240385764419/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(150194058247/10000000000000 : ℚ),(18774257281/1250000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(44128454581/400000000000 : ℚ),(551605682263/5000000000000 : ℚ)⟩, ⟨(9332946952513/10000000000000 : ℚ),(4666473476257/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(711158733151/10000000000000 : ℚ),(22223710411/312500000000 : ℚ)⟩]
                lowerPowers := ![⟨(15145889/2500000000000 : ℚ),(60583557/10000000000000 : ℚ)⟩, ⟨(17211559/10000000000000 : ℚ),(430289/250000000000 : ℚ)⟩, ⟨(8908306918071/10000000000000 : ℚ),(1113538364759/1250000000000 : ℚ)⟩]
                upperPowers := ![⟨(5966368287/10000000000000 : ℚ),(186449009/312500000000 : ℚ)⟩, ⟨(693584701/2500000000000 : ℚ),(554867761/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-3958108920707/80000000000000 : ℚ), (-125207121535059/80000000000000 : ℚ), (-7/4 : ℚ), (-389085542431/16000000000000 : ℚ)]
                slope := ![(-22747009634041/80000000000000 : ℚ), (8196334412673/3200000000000 : ℚ), (11/4 : ℚ), (14475165526151/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(25960836721/307500000000000 : ℚ), (-55586444279279/1348685000000000000 : ℚ), (-870759680951843/527666015625000 : ℚ)]
                pairSlope := ![(11590813971/1701660156250 : ℚ), (244713381500187/42146406250000000 : ℚ), (1398425696576843/527666015625000 : ℚ)]
                pairLower := ![(-323/27648 : ℚ), (19/2592 : ℚ), (1235183/1289216 : ℚ)]
                pairUpper := ![(221/3456 : ℚ), (491/10196 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(8943365823931/10000000000000 : ℚ),(2235841455983/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27791824459/2000000000000 : ℚ),(17369890287/1250000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(206790996673/2000000000000 : ℚ),(516977491683/5000000000000 : ℚ)⟩, ⟨(9314016378037/10000000000000 : ℚ),(4657008189019/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65796206937/1000000000000 : ℚ),(657962069371/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(48498879/10000000000000 : ℚ),(151559/31250000000 : ℚ)⟩, ⟨(13460963/10000000000000 : ℚ),(3365241/2500000000000 : ℚ)⟩, ⟨(4444628396911/5000000000000 : ℚ),(8889256793823/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(1039994351/2000000000000 : ℚ),(1299992939/2500000000000 : ℚ)⟩, ⟨(2383922209/10000000000000 : ℚ),(238392221/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
          )
        )
      )
    )
  )
private theorem cell1111111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1111111Data) reserveBounds (by decide +kernel)

private theorem cell111111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11111RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1111110Proof cell1111111Proof

private theorem cell11111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1111RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell111110Proof cell111111Proof

private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell11110Proof cell11111Proof

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1,1/2] : Fin 4 → ℝ) i) ((![1,1,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 19/100
      let c : ℝ := 37/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![0,1,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(19/100:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(37/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta19FacesThirdPart001
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1,1/2] : Fin 4 → ℝ) i) ((![1,1,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 19/100
      let c : ℝ := 37/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  exact HlawkaHalfEta19FacesThirdPart001.checkedPacket

#print axioms solution
