-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p006
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T23:58:40.808126+00:00
-- url     : https://prove2.me/submissions/0f9b5c8c-4a66-43f6-aaa4-689ee03775c3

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
namespace HlawkaHalfMinSixRelativeFace2Part008
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 3 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (5/16 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 3 (1/4 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/4 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.cell
      { offset := ![(-2927879758319/200000000000000 : ℚ), (-10455423448063/200000000000000 : ℚ), (-17/10 : ℚ), (-18056351051067/200000000000000 : ℚ)]
        slope := ![(27055487819853/200000000000000 : ℚ), (60298612326081/200000000000000 : ℚ), (27/10 : ℚ), (85057203877587/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-3928161729453/124140625000000 : ℚ), (-1465341715346307/6145000000000000 : ℚ), (-13947369281973277/137695000000000000 : ℚ)]
        pairSlope := ![(35044896920477/124140625000000 : ℚ), (19734769982403/24003906250000 : ℚ), (1106413004475219/2151484375000000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (251/664 : ℚ), (89/376 : ℚ)]
        pairUpper := ![(2341/6016 : ℚ), (39/64 : ℚ), (1101/2176 : ℚ)]
        anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(307512454353/10000000000000 : ℚ),(153756227177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(531069148559/10000000000000 : ℚ),(6638364357/125000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1116640969001/10000000000000 : ℚ),(558320484501/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78756670257/500000000000 : ℚ),(1575133405141/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(723211350689/10000000000000 : ℚ),(72321135069/1000000000000 : ℚ)⟩, ⟨(40867289309/2000000000000 : ℚ),(102168223273/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(391041352961/5000000000000 : ℚ),(782082705923/10000000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩, ⟨(794541818063/5000000000000 : ℚ),(1589083636127/10000000000000 : ℚ)⟩] }
      { offset := ![(-1103984539389/80000000000000 : ℚ), (-4036344284697/80000000000000 : ℚ), (-7/4 : ℚ), (-7041590979259/80000000000000 : ℚ)]
        slope := ![(10093572931409/80000000000000 : ℚ), (23032108420739/80000000000000 : ℚ), (11/4 : ℚ), (6563896206901/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-484119906431919/15890000000000000 : ℚ), (-2912873427420971/12290000000000000 : ℚ), (-13670727113628699/137695000000000000 : ℚ)]
        pairSlope := ![(33519663106693/124140625000000 : ℚ), (19424712490713/24003906250000 : ℚ), (1075240788797163/2151484375000000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (251/664 : ℚ), (89/376 : ℚ)]
        pairUpper := ![(2341/6016 : ℚ), (39/64 : ℚ), (1101/2176 : ℚ)]
        anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1126212133/39062500000 : ℚ),(288310306049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(502970784231/10000000000000 : ℚ),(62871348029/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(261728504781/2500000000000 : ℚ),(8375312153/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1491794592477/10000000000000 : ℚ),(745897296239/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(86109393197/1250000000000 : ℚ),(688875145577/10000000000000 : ℚ)⟩, ⟨(190132318781/10000000000000 : ℚ),(95066159391/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(746031837639/10000000000000 : ℚ),(18650795941/250000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩, ⟨(767932735609/5000000000000 : ℚ),(1535865471219/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-31064306046657/200000000000000 : ℚ)]
        slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (119693834660907/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-73796443224037/916250000000000 : ℚ), (-3261959327073/10000000000000 : ℚ), (-21742692799750131/126190000000000000 : ℚ)]
        pairSlope := ![(508158037439/1145312500000 : ℚ), (308041531001/312500000000 : ℚ), (13486076236737/19717187500000 : ℚ)]
        pairLower := ![(7/32 : ℚ), (1181/2656 : ℚ), (479/1504 : ℚ)]
        pairUpper := ![(1391/3008 : ℚ), (21/32 : ℚ), (615/1088 : ℚ)]
        anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(456828030097/5000000000000 : ℚ),(182731212039/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55413812343/250000000000 : ℚ),(2216552493721/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1121137638133/10000000000000 : ℚ),(560568819067/5000000000000 : ℚ)⟩, ⟨(9106819399/200000000000 : ℚ),(455340969951/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1246330160387/10000000000000 : ℚ),(311582540097/2500000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(1714568269/8000000000 : ℚ),(2143210336251/10000000000000 : ℚ)⟩] }
      { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-2447349568417/16000000000000 : ℚ)]
        slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (46650460775369/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-576158372849187/7330000000000000 : ℚ), (-457973870634303/1405000000000000 : ℚ), (-4298597887954643/25238000000000000 : ℚ)]
        pairSlope := ![(49167870013723/114531250000000 : ℚ), (85633811099467/87812500000000 : ℚ), (4127132693817/6161621093750 : ℚ)]
        pairLower := ![(7/32 : ℚ), (1181/2656 : ℚ), (479/1504 : ℚ)]
        pairUpper := ![(1391/3008 : ℚ), (21/32 : ℚ), (615/1088 : ℚ)]
        anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87405341729/1000000000000 : ℚ),(874053417291/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2120475489789/10000000000000 : ℚ),(212047548979/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(538307001311/5000000000000 : ℚ),(1076614002623/10000000000000 : ℚ)⟩, ⟨(215011216577/5000000000000 : ℚ),(86004486631/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1199183294103/10000000000000 : ℚ),(149897911763/1250000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1041470829857/5000000000000 : ℚ),(416588331943/2000000000000 : ℚ)⟩] }
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 3 (3/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-42488417571961/200000000000000 : ℚ), (-17/10 : ℚ), (-48456206108189/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (145783044059103/200000000000000 : ℚ), (27/10 : ℚ), (158360020893837/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2121484103056883/14555000000000000 : ℚ), (-361038330739827/1103750000000000 : ℚ), (-27792723112051021/94772500000000000 : ℚ)]
          pairSlope := ![(17601504023529/28427734375000 : ℚ), (2723814604507/2759375000000 : ℚ), (1365005349117359/1480820312500000 : ℚ)]
          pairLower := ![(3555/12032 : ℚ), (467/1048 : ℚ), (643/1504 : ℚ)]
          pairUpper := ![(3233/6016 : ℚ), (21/32 : ℚ), (2503/3968 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(24993186807/200000000000 : ℚ),(1249659340351/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89073908287/625000000000 : ℚ),(1425182532593/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1349843000547/5000000000000 : ℚ),(539937200219/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(586518595903/2000000000000 : ℚ),(733148244879/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(371838890833/10000000000000 : ℚ),(185919445417/5000000000000 : ℚ)⟩, ⟨(1127665034247/10000000000000 : ℚ),(140958129281/1250000000000 : ℚ)⟩, ⟨(40332993867/400000000000 : ℚ),(252081211669/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1869839233261/10000000000000 : ℚ),(934919616631/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(2882045298449/10000000000000 : ℚ),(57640905969/200000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-16834243102961/80000000000000 : ℚ), (-7/4 : ℚ), (-19245511654233/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (57149160431451/80000000000000 : ℚ), (11/4 : ℚ), (62230803203899/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4181928206978567/29110000000000000 : ℚ), (-1443169523424729/4415000000000000 : ℚ), (-1385894910463209/4738625000000000 : ℚ)]
          pairSlope := ![(68752696244027/113710937500000 : ℚ), (269477575977281/275937500000000 : ℚ), (1347742823045357/1480820312500000 : ℚ)]
          pairLower := ![(3555/12032 : ℚ), (467/1048 : ℚ), (643/1504 : ℚ)]
          pairUpper := ![(3233/6016 : ℚ), (21/32 : ℚ), (2503/3968 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(300611483981/2500000000000 : ℚ),(48097837437/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42958731371/312500000000 : ℚ),(1374679403873/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(64942227763/250000000000 : ℚ),(2597689110521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(353584109113/1250000000000 : ℚ),(565734574581/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(349848406407/10000000000000 : ℚ),(43731050801/1250000000000 : ℚ)⟩, ⟨(1082998597669/10000000000000 : ℚ),(108299859767/1000000000000 : ℚ)⟩, ⟨(193276308203/2000000000000 : ℚ),(120797692627/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(453167932687/2500000000000 : ℚ),(1812671730749/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(2816406006417/10000000000000 : ℚ),(1408203003209/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-71241186450357/200000000000000 : ℚ), (-17/10 : ℚ), (-70198818159553/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (201852461875203/200000000000000 : ℚ), (27/10 : ℚ), (39997566676017/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1350851482766301/5575000000000000 : ℚ), (-361038330739827/1103750000000000 : ℚ), (-75358847218910749/169430000000000000 : ℚ)]
          pairSlope := ![(18077731776859/21777343750000 : ℚ), (2723814604507/2759375000000 : ℚ), (1565521744924549/1323671875000000 : ℚ)]
          pairLower := ![(9161/24064 : ℚ), (467/1048 : ℚ), (1573/3008 : ℚ)]
          pairUpper := ![(921/1504 : ℚ), (21/32 : ℚ), (699/992 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(523832253311/2500000000000 : ℚ),(419065802649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1032335561169/5000000000000 : ℚ),(2064671122339/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(934502138311/2500000000000 : ℚ),(747601710649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3703478395927/10000000000000 : ℚ),(462934799491/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18428614363/250000000000 : ℚ),(737144574521/10000000000000 : ℚ)⟩, ⟨(1127665034247/10000000000000 : ℚ),(140958129281/1250000000000 : ℚ)⟩, ⟨(173707034003/1000000000000 : ℚ),(1737070340031/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(532061505901/2000000000000 : ℚ),(1330153764753/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(485754544893/1250000000000 : ℚ),(777207271829/2000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-28497768817081/80000000000000 : ℚ), (-7/4 : ℚ), (-28073138779767/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (79890211039199/80000000000000 : ℚ), (11/4 : ℚ), (15826123317719/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-13430244275997631/55750000000000000 : ℚ), (-1443169523424729/4415000000000000 : ℚ), (-1514224154314981/3388600000000000 : ℚ)]
          pairSlope := ![(5562073854582/6805419921875 : ℚ), (269477575977281/275937500000000 : ℚ), (778381015234701/661835937500000 : ℚ)]
          pairLower := ![(9161/24064 : ℚ), (467/1048 : ℚ), (1573/3008 : ℚ)]
          pairUpper := ![(921/1504 : ℚ), (21/32 : ℚ), (699/992 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(127222182219/625000000000 : ℚ),(407110983101/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2005224198553/10000000000000 : ℚ),(1002612099277/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1815686614527/5000000000000 : ℚ),(726274645811/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(899211552143/2500000000000 : ℚ),(3596846208573/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(351197512331/5000000000000 : ℚ),(702395024663/10000000000000 : ℚ)⟩, ⟨(1082998597669/10000000000000 : ℚ),(108299859767/1000000000000 : ℚ)⟩, ⟨(1681666796701/10000000000000 : ℚ),(840833398351/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1297933487579/5000000000000 : ℚ),(2595866975159/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(3818608499473/10000000000000 : ℚ),(1909304249737/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (3/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-42488417571961/200000000000000 : ℚ), (-17/10 : ℚ), (-43220128206063/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (145783044059103/200000000000000 : ℚ), (27/10 : ℚ), (147358784052387/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-14307130848388499/114690000000000000 : ℚ), (-34679796792592651/162135000000000000 : ℚ), (-685576435455344879/2243735000000000000 : ℚ)]
          pairSlope := ![(12654460132811/22400390625000 : ℚ), (7672636402871339/10133437500000000 : ℚ), (6623058294503673/7011671875000000 : ℚ)]
          pairLower := ![(1655/6016 : ℚ), (251/664 : ℚ), (4759/10912 : ℚ)]
          pairUpper := ![(24709/48128 : ℚ), (1183/2096 : ℚ), (4163/6528 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(24993186807/200000000000 : ℚ),(1249659340351/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1271180241353/10000000000000 : ℚ),(635590120677/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1349843000547/5000000000000 : ℚ),(539937200219/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(136443318567/500000000000 : ℚ),(2728866371341/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(38329528191/1250000000000 : ℚ),(306636225529/10000000000000 : ℚ)⟩, ⟨(723211350689/10000000000000 : ℚ),(72321135069/1000000000000 : ℚ)⟩, ⟨(212804414981/2000000000000 : ℚ),(532011037453/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1652855388593/10000000000000 : ℚ),(826427694297/5000000000000 : ℚ)⟩, ⟨(85381218879/400000000000 : ℚ),(266816308997/1250000000000 : ℚ)⟩, ⟨(148409232871/500000000000 : ℚ),(2968184657421/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-16834243102961/80000000000000 : ℚ), (-7/4 : ℚ), (-17129568089967/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (57149160431451/80000000000000 : ℚ), (11/4 : ℚ), (57785143146181/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2812630401829013/22938000000000000 : ℚ), (-13754688398169631/64854000000000000 : ℚ), (-1368448320637399941/4487470000000000000 : ℚ)]
          pairSlope := ![(61626040533707/112001953125000 : ℚ), (15064267920173911/20266875000000000 : ℚ), (4089902527244523/4382294921875000 : ℚ)]
          pairLower := ![(1655/6016 : ℚ), (251/664 : ℚ), (4759/10912 : ℚ)]
          pairUpper := ![(24709/48128 : ℚ), (1183/2096 : ℚ), (4163/6528 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(300611483981/2500000000000 : ℚ),(48097837437/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1223540577853/10000000000000 : ℚ),(611770288927/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(64942227763/250000000000 : ℚ),(2597689110521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(525319483147/2000000000000 : ℚ),(328324676967/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(143736800437/5000000000000 : ℚ),(2299788807/80000000000 : ℚ)⟩, ⟨(86109393197/1250000000000 : ℚ),(688875145577/10000000000000 : ℚ)⟩, ⟨(63798610913/625000000000 : ℚ),(1020777774609/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(319733190531/2000000000000 : ℚ),(99916622041/625000000000 : ℚ)⟩, ⟨(2074349984183/10000000000000 : ℚ),(259293748023/1250000000000 : ℚ)⟩, ⟨(362770732679/1250000000000 : ℚ),(2902165861433/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-71241186450357/200000000000000 : ℚ), (-17/10 : ℚ), (-61014265809419/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (201852461875203/200000000000000 : ℚ), (27/10 : ℚ), (36617621156379/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5588985036922411/27700000000000000 : ℚ), (-34679796792592651/162135000000000000 : ℚ), (-494259369841043/1079843750000000 : ℚ)]
          pairSlope := ![(80525270862719/108203125000000 : ℚ), (7672636402871339/10133437500000000 : ℚ), (162434184812889/134980468750000 : ℚ)]
          pairLower := ![(4213/12032 : ℚ), (251/664 : ℚ), (11569/21824 : ℚ)]
          pairUpper := ![(6983/12032 : ℚ), (1183/2096 : ℚ), (1159/1632 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(523832253311/2500000000000 : ℚ),(419065802649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1794537229687/10000000000000 : ℚ),(224317153711/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(934502138311/2500000000000 : ℚ),(747601710649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1695260238721/5000000000000 : ℚ),(3390520477443/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(147036387989/2500000000000 : ℚ),(588145551957/10000000000000 : ℚ)⟩, ⟨(723211350689/10000000000000 : ℚ),(72321135069/1000000000000 : ℚ)⟩, ⟨(360417574379/2000000000000 : ℚ),(225260983987/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(2301449187333/10000000000000 : ℚ),(1150724593667/5000000000000 : ℚ)⟩, ⟨(85381218879/400000000000 : ℚ),(266816308997/1250000000000 : ℚ)⟩, ⟨(3968997818223/10000000000000 : ℚ),(248062363639/625000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-28497768817081/80000000000000 : ℚ), (-7/4 : ℚ), (-973475004363/3200000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (79890211039199/80000000000000 : ℚ), (11/4 : ℚ), (72255907105261/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1107740710892049/5540000000000000 : ℚ), (-13754688398169631/64854000000000000 : ℚ), (-28815818832943907/62630937500000000 : ℚ)]
          pairSlope := ![(15807057973317/21640625000000 : ℚ), (15064267920173911/20266875000000000 : ℚ), (37492530825176097/31315468750000000 : ℚ)]
          pairLower := ![(4213/12032 : ℚ), (251/664 : ℚ), (11569/21824 : ℚ)]
          pairUpper := ![(6983/12032 : ℚ), (1183/2096 : ℚ), (1159/1632 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(127222182219/625000000000 : ℚ),(407110983101/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69533928883/400000000000 : ℚ),(434587055519/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1815686614527/5000000000000 : ℚ),(726274645811/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26274875311/80000000000 : ℚ),(821089853469/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(55808133611/1000000000000 : ℚ),(558081336111/10000000000000 : ℚ)⟩, ⟨(86109393197/1250000000000 : ℚ),(688875145577/10000000000000 : ℚ)⟩, ⟨(174579818347/1000000000000 : ℚ),(1745798183471/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(447936649633/2000000000000 : ℚ),(1119841624083/5000000000000 : ℚ)⟩, ⟨(2074349984183/10000000000000 : ℚ),(259293748023/1250000000000 : ℚ)⟩, ⟨(3901656433437/10000000000000 : ℚ),(1950828216719/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 3 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (1/4 : ℚ)

private def cell010LeftUpper : Fin 4 → ℚ := Function.update cell01LeftUpper 2 (13/32 : ℚ)
private def cell010RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (13/32 : ℚ)

private def cell0100Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-49693724534573/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (160894553332113/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-130732505295543/839375000000000 : ℚ), (-712414631581317/1453750000000000 : ℚ), (-1164051254905568623/4453810000000000000 : ℚ)]
        pairSlope := ![(13363566569529/20984375000000 : ℚ), (28312887122099/22714843750000 : ℚ), (30057200427757327/34795390625000000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (1183/2096 : ℚ), (301/752 : ℚ)]
        pairUpper := ![(3223/6016 : ℚ), (45/64 : ℚ), (26947/43648 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182697516671/1250000000000 : ℚ),(1461580133369/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2979528765409/10000000000000 : ℚ),(297952876541/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(85381218879/400000000000 : ℚ),(266816308997/1250000000000 : ℚ)⟩, ⟨(210999476201/2500000000000 : ℚ),(168799580961/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(927132264109/5000000000000 : ℚ),(1854264528219/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩, ⟨(543881635341/2000000000000 : ℚ),(1359704088353/5000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-3949248073629/16000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (63256333555459/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-206339295481037/1343000000000000 : ℚ), (-1433732036977719/2907500000000000 : ℚ), (-231736462183837633/890762000000000000 : ℚ)]
        pairSlope := ![(4080563780543/6557617187500 : ℚ), (225551358942669/181718750000000 : ℚ), (29624086493354837/34795390625000000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (1183/2096 : ℚ), (301/752 : ℚ)]
        pairUpper := ![(3223/6016 : ℚ), (45/64 : ℚ), (26947/43648 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70522287029/500000000000 : ℚ),(1410445740581/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(718821972221/2500000000000 : ℚ),(575057577777/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2074349984183/10000000000000 : ℚ),(259293748023/1250000000000 : ℚ)⟩, ⟨(403114857931/5000000000000 : ℚ),(806229715863/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1797294785553/10000000000000 : ℚ),(898647392777/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(2654615969893/10000000000000 : ℚ),(1327307984947/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-47906335718713/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (6289046577999/8000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-1890217306004733/12598750000000000 : ℚ), (-35683174859794103/97867500000000000 : ℚ), (-39695872883794837/145210000000000000 : ℚ)]
        pairSlope := ![(1522031220483/2460693359375 : ℚ), (12634744925563859/12233437500000000 : ℚ), (503087690284601/567226562500000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (679/1328 : ℚ), (203/496 : ℚ)]
        pairUpper := ![(25119/48128 : ℚ), (2615/4192 : ℚ), (1359/2176 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(704504937039/5000000000000 : ℚ),(1409009874079/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1455797818981/5000000000000 : ℚ),(2911595637963/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(13076863033/80000000000 : ℚ),(817303939563/5000000000000 : ℚ)⟩, ⟨(17925396529/200000000000 : ℚ),(896269826451/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1727954229743/10000000000000 : ℚ),(107997139359/625000000000 : ℚ)⟩, ⟨(21848728211/78125000000 : ℚ),(2796637211009/10000000000000 : ℚ)⟩, ⟨(342470828/1220703125 : ℚ),(2805521022977/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-19023096941783/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (61772174514347/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1490434477302061/10079000000000000 : ℚ), (-5951379701419847/16311250000000000 : ℚ), (-316349036543791/1161680000000000 : ℚ)]
        pairSlope := ![(29716026315679/49213867187500 : ℚ), (1042656689877017/1019453125000000 : ℚ), (24810407094599/28361328125000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (679/1328 : ℚ), (203/496 : ℚ)]
        pairUpper := ![(25119/48128 : ℚ), (2615/4192 : ℚ), (1359/2176 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1358792638697/10000000000000 : ℚ),(679396319349/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(175489132143/625000000000 : ℚ),(2807826114289/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1580691700207/10000000000000 : ℚ),(98793231263/625000000000 : ℚ)⟩, ⟨(214278946541/2500000000000 : ℚ),(171423157233/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1672678448163/10000000000000 : ℚ),(418169612041/2500000000000 : ℚ)⟩, ⟨(546284211071/2000000000000 : ℚ),(682855263839/2500000000000 : ℚ)⟩, ⟨(685064659911/2500000000000 : ℚ),(548051727929/2000000000000 : ℚ)⟩] }
    )
  )
private theorem cell0100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell010LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0100Data) reserveBounds (by decide +kernel)

private def cell0101Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 3 (1/8 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-48813562826737/200000000000000 : ℚ), (-17/10 : ℚ), (-64429446252193/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (159094351648233/200000000000000 : ℚ), (27/10 : ℚ), (189475371316431/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-127689423364389/557500000000000 : ℚ), (-808453259029311/1322500000000000 : ℚ), (-49193076800619367/145690000000000000 : ℚ)]
          pairSlope := ![(3397419945203/4355468750000 : ℚ), (236112302033297/165312500000000 : ℚ), (22529542808954247/22764062500000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (2615/4192 : ℚ), (725/1504 : ℚ)]
          pairUpper := ![(417/752 : ℚ), (3/4 : ℚ), (3405/5456 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(717846512157/5000000000000 : ℚ),(287138604863/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(947491856649/5000000000000 : ℚ),(1894983713299/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(2946191697189/10000000000000 : ℚ),(294619169719/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1754401586263/5000000000000 : ℚ),(3508803172527/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(21848728211/78125000000 : ℚ),(2796637211009/10000000000000 : ℚ)⟩, ⟨(1394259010561/10000000000000 : ℚ),(697129505281/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2035069187699/10000000000000 : ℚ),(20350691877/100000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1399991638211/5000000000000 : ℚ),(2799983276423/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-155120659459/640000000000 : ℚ), (-7/4 : ℚ), (-25725027111137/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (62527881052989/80000000000000 : ℚ), (11/4 : ℚ), (74852103867783/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-63362540915949/278750000000000 : ℚ), (-3267101270149551/5290000000000000 : ℚ), (-24582662745951623/72845000000000000 : ℚ)]
          pairSlope := ![(2669916442493/3484375000000 : ℚ), (9442065225311/6612500000000 : ℚ), (348197636210347/355688476562500 : ℚ)]
          pairLower := ![(13/32 : ℚ), (2615/4192 : ℚ), (725/1504 : ℚ)]
          pairUpper := ![(417/752 : ℚ), (3/4 : ℚ), (3405/5456 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(55400235521/400000000000 : ℚ),(692502944013/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(459375484127/2500000000000 : ℚ),(1837501936509/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(2842176411499/10000000000000 : ℚ),(5684352823/20000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1701184178813/5000000000000 : ℚ),(3402368357627/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(546284211071/2000000000000 : ℚ),(682855263839/2500000000000 : ℚ)⟩, ⟨(268861095597/2000000000000 : ℚ),(672152738993/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(395189216227/2000000000000 : ℚ),(123496630071/625000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(2734749648289/10000000000000 : ℚ),(273474964829/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-69578034038587/200000000000000 : ℚ), (-17/10 : ℚ), (-16370408799723/40000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (198872478558621/200000000000000 : ℚ), (27/10 : ℚ), (220292494489341/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1354156579226059/4360312500000000 : ℚ), (-808453259029311/1322500000000000 : ℚ), (-13959633389980669/31247500000000000 : ℚ)]
          pairSlope := ![(32032978720451/34064941406250 : ℚ), (236112302033297/165312500000000 : ℚ), (24676190334164963/20994414062500000 : ℚ)]
          pairLower := ![(44671/96256 : ℚ), (2615/4192 : ℚ), (6579/12032 : ℚ)]
          pairUpper := ![(229/376 : ℚ), (3/4 : ℚ), (1849/2728 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(2046412765839/10000000000000 : ℚ),(25580159573/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2407413058781/10000000000000 : ℚ),(1203706529391/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3682823677011/10000000000000 : ℚ),(920705919253/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4079490638691/10000000000000 : ℚ),(1019872659673/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(251677406273/2000000000000 : ℚ),(629193515683/5000000000000 : ℚ)⟩, ⟨(21848728211/78125000000 : ℚ),(2796637211009/10000000000000 : ℚ)⟩, ⟨(979692029669/5000000000000 : ℚ),(1959384059339/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2621492508831/10000000000000 : ℚ),(81921640901/312500000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(3499047772707/10000000000000 : ℚ),(874761943177/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-5564061007167/16000000000000 : ℚ), (-7/4 : ℚ), (-32826598338069/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (15735270696629/16000000000000 : ℚ), (11/4 : ℚ), (87412965752849/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7207218194831031/23255000000000000 : ℚ), (-3267101270149551/5290000000000000 : ℚ), (-28045271333471153/62495000000000000 : ℚ)]
          pairSlope := ![(4218394338833/4541992187500 : ℚ), (9442065225311/6612500000000 : ℚ), (24529915633493919/20994414062500000 : ℚ)]
          pairLower := ![(44671/96256 : ℚ), (2615/4192 : ℚ), (6579/12032 : ℚ)]
          pairUpper := ![(229/376 : ℚ), (3/4 : ℚ), (1849/2728 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(397432929083/2000000000000 : ℚ),(248395580677/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1172378512073/5000000000000 : ℚ),(2344757024147/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3576197885597/10000000000000 : ℚ),(1788098942799/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3973316625129/10000000000000 : ℚ),(397331662513/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(302749988833/2500000000000 : ℚ),(1210999955333/10000000000000 : ℚ)⟩, ⟨(546284211071/2000000000000 : ℚ),(682855263839/2500000000000 : ℚ)⟩, ⟨(475281250831/2500000000000 : ℚ),(76045000133/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(2557296020917/10000000000000 : ℚ),(1278648010459/5000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(3431661949321/10000000000000 : ℚ),(1715830974661/5000000000000 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-70866394699531/200000000000000 : ℚ)]
        slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (201183190875441/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-731112676276277/2875000000000000 : ℚ), (-29664636999617357/61045000000000000 : ℚ), (-28193636143009041/71974000000000000 : ℚ)]
        pairSlope := ![(75667817407279/89843750000000 : ℚ), (4710228542469073/3815312500000000 : ℚ), (2467192805532631/2249187500000000 : ℚ)]
        pairLower := ![(13/32 : ℚ), (1535/2656 : ℚ), (5345/10912 : ℚ)]
        pairUpper := ![(1797/3008 : ℚ), (179/262 : ℚ), (93/136 : ℚ)]
        anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(416861145291/2000000000000 : ℚ),(260538215807/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3725614645841/10000000000000 : ℚ),(1862807322921/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1137749986309/5000000000000 : ℚ),(2275499972619/10000000000000 : ℚ)⟩, ⟨(1455851408709/10000000000000 : ℚ),(145585140871/1000000000000 : ℚ)⟩]
        upperPowers := ![⟨(622113564393/2500000000000 : ℚ),(2488454257573/10000000000000 : ℚ)⟩, ⟨(3575112372821/10000000000000 : ℚ),(1787556186411/5000000000000 : ℚ)⟩, ⟨(895960610831/2500000000000 : ℚ),(143353697733/400000000000 : ℚ)⟩] }
      { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-1133803055911/3200000000000 : ℚ)]
        slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (79617546002467/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-727211672473051/2875000000000000 : ℚ), (-179051308020986561/366270000000000000 : ℚ), (-4416014682395063/11245937500000000 : ℚ)]
        pairSlope := ![(74512112083877/89843750000000 : ℚ), (14066322133228979/11445937500000000 : ℚ), (244815105324449/224918750000000 : ℚ)]
        pairLower := ![(13/32 : ℚ), (1535/2656 : ℚ), (5345/10912 : ℚ)]
        pairUpper := ![(1797/3008 : ℚ), (179/262 : ℚ), (93/136 : ℚ)]
        anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16197186513/80000000000 : ℚ),(1012324157063/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(904744840937/2500000000000 : ℚ),(3618979363749/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2213965505321/10000000000000 : ℚ),(1106982752661/5000000000000 : ℚ)⟩, ⟨(1404815267981/10000000000000 : ℚ),(702407633991/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1212587755823/5000000000000 : ℚ),(2425175511647/10000000000000 : ℚ)⟩, ⟨(876914583661/2500000000000 : ℚ),(701531666929/2000000000000 : ℚ)⟩, ⟨(3516382503831/10000000000000 : ℚ),(439547812979/1250000000000 : ℚ)⟩] }
    )
  )
private theorem cell0101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell010RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0101Data) reserveBounds (by decide +kernel)

private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  covered_rational_split 2 cell0100Proof cell0101Proof

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (1/8 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 0 (1/8 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 3 (3/8 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-70906575860499/200000000000000 : ℚ), (-17/10 : ℚ), (-77572155555069/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (201255005583549/200000000000000 : ℚ), (27/10 : ℚ), (42593607354537/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10730412973571287/37070000000000000 : ℚ), (-712414631581317/1453750000000000 : ℚ), (-15227646464599237/33577937500000000 : ℚ)]
          pairSlope := ![(13064946755239/14480468750000 : ℚ), (28312887122099/22714843750000 : ℚ), (12448976486432937/10493105468750000 : ℚ)]
          pairLower := ![(10743/24064 : ℚ), (1183/2096 : ℚ), (1655/3008 : ℚ)]
          pairUpper := ![(7225/12032 : ℚ), (45/64 : ℚ), (59461/87296 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2085487525307/10000000000000 : ℚ),(521371881327/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71297937091/312500000000 : ℚ),(2281533986913/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(3726944547843/10000000000000 : ℚ),(931736136961/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3943852532827/10000000000000 : ℚ),(985963133207/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1133302752123/10000000000000 : ℚ),(283325688031/2500000000000 : ℚ)⟩, ⟨(85381218879/400000000000 : ℚ),(266816308997/1250000000000 : ℚ)⟩, ⟨(1992528071959/10000000000000 : ℚ),(49813201799/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(315398838101/1250000000000 : ℚ),(2523190704809/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩, ⟨(3546028600621/10000000000000 : ℚ),(1773014300311/5000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-5672289146151/16000000000000 : ℚ), (-7/4 : ℚ), (-31079232978133/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (79646802470961/80000000000000 : ℚ), (11/4 : ℚ), (84422588137371/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-10695106822209599/37070000000000000 : ℚ), (-1433732036977719/2907500000000000 : ℚ), (-1224046176441794303/2686235000000000000 : ℚ)]
          pairSlope := ![(8055485482533/9050292968750 : ℚ), (225551358942669/181718750000000 : ℚ), (24757113814644233/20986210937500000 : ℚ)]
          pairLower := ![(10743/24064 : ℚ), (1183/2096 : ℚ), (1655/3008 : ℚ)]
          pairUpper := ![(7225/12032 : ℚ), (45/64 : ℚ), (59461/87296 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(405163510439/2000000000000 : ℚ),(506454388049/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1109972606361/5000000000000 : ℚ),(2219945212723/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(144812368129/400000000000 : ℚ),(1810154601613/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(95934759247/250000000000 : ℚ),(3837390369881/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(108851352913/1000000000000 : ℚ),(1088513529131/10000000000000 : ℚ)⟩, ⟨(2074349984183/10000000000000 : ℚ),(259293748023/1250000000000 : ℚ)⟩, ⟨(1933884163641/10000000000000 : ℚ),(966942081821/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1229829997121/5000000000000 : ℚ),(2459659994243/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(173929853701/500000000000 : ℚ),(3478597074021/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-101746749585559/200000000000000 : ℚ), (-17/10 : ℚ), (-100675571685591/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (252635306020677/200000000000000 : ℚ), (27/10 : ℚ), (250957389965139/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-29282247174846607/73070000000000000 : ℚ), (-712414631581317/1453750000000000 : ℚ), (-23312269449130033/38383906250000000 : ℚ)]
          pairSlope := ![(15734380917619/14271484375000 : ℚ), (28312887122099/22714843750000 : ℚ), (2728083495694469/1919195312500000 : ℚ)]
          pairLower := ![(24709/48128 : ℚ), (1183/2096 : ℚ), (3761/6016 : ℚ)]
          pairUpper := ![(2001/3008 : ℚ), (45/64 : ℚ), (16257/21824 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2992551458397/10000000000000 : ℚ),(1496275729199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592209245209/2000000000000 : ℚ),(1480523113023/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(187137263719/400000000000 : ℚ),(292401974561/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1161839768357/2500000000000 : ℚ),(4647359073429/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1652855388593/10000000000000 : ℚ),(826427694297/5000000000000 : ℚ)⟩, ⟨(85381218879/400000000000 : ℚ),(266816308997/1250000000000 : ℚ)⟩, ⟨(2813117456893/10000000000000 : ℚ),(1406558728447/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1663362849489/5000000000000 : ℚ),(3326725698979/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩, ⟨(4515297213363/10000000000000 : ℚ),(1128824303341/2500000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-1638802890271/3200000000000 : ℚ), (-7/4 : ℚ), (-40530799534467/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (20130289810257/16000000000000 : ℚ), (11/4 : ℚ), (19992672574809/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-29358779945373957/73070000000000000 : ℚ), (-1433732036977719/2907500000000000 : ℚ), (-753567089202437437/1228285000000000000 : ℚ)]
          pairSlope := ![(78064304783167/71357421875000 : ℚ), (225551358942669/181718750000000 : ℚ), (27269677459955711/19191953125000000 : ℚ)]
          pairLower := ![(24709/48128 : ℚ), (1183/2096 : ℚ), (3761/6016 : ℚ)]
          pairUpper := ![(2001/3008 : ℚ), (45/64 : ℚ), (16257/21824 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(23411469861/80000000000 : ℚ),(1463216866313/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2895057109603/10000000000000 : ℚ),(723764277401/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4575065865967/10000000000000 : ℚ),(285941616623/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4543789221547/10000000000000 : ℚ),(1135947305387/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(319733190531/2000000000000 : ℚ),(99916622041/625000000000 : ℚ)⟩, ⟨(2074349984183/10000000000000 : ℚ),(259293748023/1250000000000 : ℚ)⟩, ⟨(1373907977983/5000000000000 : ℚ),(2747815955967/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(25465692247/78125000000 : ℚ),(3259608607617/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(4449299543659/10000000000000 : ℚ),(222464977183/500000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (3/8 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-19034932750281/40000000000000 : ℚ), (-17/10 : ℚ), (-101977889186361/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (242234106913179/200000000000000 : ℚ), (27/10 : ℚ), (252996508284849/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3477187251313947/8521250000000000 : ℚ), (-808453259029311/1322500000000000 : ℚ), (-108898572103423123/189290000000000000 : ℚ)]
          pairSlope := ![(9261202743689/8321533203125 : ℚ), (236112302033297/165312500000000 : ℚ), (26418187369109613/19224765625000000 : ℚ)]
          pairLower := ![(25119/48128 : ℚ), (2615/4192 : ℚ), (3679/6016 : ℚ)]
          pairUpper := ![(499/752 : ℚ), (3/4 : ℚ), (3991/5456 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(349906852027/1250000000000 : ℚ),(2799254816217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59986993639/200000000000 : ℚ),(2999349681951/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(70090887417/156250000000 : ℚ),(4485816794689/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4685120523793/10000000000000 : ℚ),(2342560261897/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1727954229743/10000000000000 : ℚ),(107997139359/625000000000 : ℚ)⟩, ⟨(21848728211/78125000000 : ℚ),(2796637211009/10000000000000 : ℚ)⟩, ⟨(530114017689/2000000000000 : ℚ),(1325285044223/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3304329164839/10000000000000 : ℚ),(82608229121/250000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1074731299941/2500000000000 : ℚ),(859785039953/2000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-7655269959909/16000000000000 : ℚ), (-7/4 : ℚ), (-41064870131849/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (19277657238631/16000000000000 : ℚ), (11/4 : ℚ), (100799589858407/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6974512095937319/17042500000000000 : ℚ), (-3267101270149551/5290000000000000 : ℚ), (-109894769548847501/189290000000000000 : ℚ)]
          pairSlope := ![(9191910387304/8321533203125 : ℚ), (9442065225311/6612500000000 : ℚ), (26381242136259263/19224765625000000 : ℚ)]
          pairLower := ![(25119/48128 : ℚ), (2615/4192 : ℚ), (3679/6016 : ℚ)]
          pairUpper := ![(499/752 : ℚ), (3/4 : ℚ), (3991/5456 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(34175312321/125000000000 : ℚ),(2734024985681/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(366650626177/1250000000000 : ℚ),(2933205009417/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(1095321434013/2500000000000 : ℚ),(4381285736053/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2290899769509/5000000000000 : ℚ),(4581799539019/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1672678448163/10000000000000 : ℚ),(418169612041/2500000000000 : ℚ)⟩, ⟨(546284211071/2000000000000 : ℚ),(682855263839/2500000000000 : ℚ)⟩, ⟨(2586189777213/10000000000000 : ℚ),(1293094888607/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3237258939619/10000000000000 : ℚ),(161862946981/500000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(2116119850741/5000000000000 : ℚ),(4232239701483/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-126012570031289/200000000000000 : ℚ), (-17/10 : ℚ), (-124965586537373/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (289056296044503/200000000000000 : ℚ), (27/10 : ℚ), (287541815136057/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-13918819066195011/26630000000000000 : ℚ), (-808453259029311/1322500000000000 : ℚ), (-3237880412853441171/4468510000000000000 : ℚ)]
          pairSlope := ![(84348670913281/65014648437500 : ℚ), (236112302033297/165312500000000 : ℚ), (13839703536785599/8727558593750000 : ℚ)]
          pairLower := ![(55805/96256 : ℚ), (2615/4192 : ℚ), (8137/12032 : ℚ)]
          pairUpper := ![(135/188 : ℚ), (3/4 : ℚ), (1071/1364 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1853126029871/5000000000000 : ℚ),(3706252059743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(229716151723/625000000000 : ℚ),(3675458427569/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(2676447185597/5000000000000 : ℚ),(1070578874239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1064969685689/2000000000000 : ℚ),(2662424214223/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2294892338283/10000000000000 : ℚ),(573723084571/2500000000000 : ℚ)⟩, ⟨(21848728211/78125000000 : ℚ),(2796637211009/10000000000000 : ℚ)⟩, ⟨(869523930909/2500000000000 : ℚ),(3478095723637/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2044772455453/5000000000000 : ℚ),(4089544910907/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(520514427131/1000000000000 : ℚ),(5205144271311/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-50942505577261/80000000000000 : ℚ), (-7/4 : ℚ), (-50511441637493/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (115618856099549/80000000000000 : ℚ), (11/4 : ℚ), (114995314195663/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1752789095222157/3328750000000000 : ℚ), (-3267101270149551/5290000000000000 : ℚ), (-820326990946683297/1117127500000000000 : ℚ)]
          pairSlope := ![(84092490793143/65014648437500 : ℚ), (9442065225311/6612500000000 : ℚ), (27756384451901303/17455117187500000 : ℚ)]
          pairLower := ![(55805/96256 : ℚ), (2615/4192 : ℚ), (8137/12032 : ℚ)]
          pairUpper := ![(135/188 : ℚ), (3/4 : ℚ), (1071/1364 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1819375199187/5000000000000 : ℚ),(29110003187/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1803980058481/5000000000000 : ℚ),(3607960116963/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(5255402549979/10000000000000 : ℚ),(262770127499/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2613529868083/5000000000000 : ℚ),(5227059736167/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(223318437803/1000000000000 : ℚ),(2233184378031/10000000000000 : ℚ)⟩, ⟨(546284211071/2000000000000 : ℚ),(682855263839/2500000000000 : ℚ)⟩, ⟨(1705367017887/5000000000000 : ℚ),(136429361431/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(4022386309799/10000000000000 : ℚ),(20111931549/50000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(5142585564563/10000000000000 : ℚ),(1285646391141/2500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-81056205614959/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (43788292920387/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-299437155692069/997000000000000 : ℚ), (-35683174859794103/97867500000000000 : ℚ), (-102681189407526721/195020000000000000 : ℚ)]
        pairSlope := ![(1139563588647/1217041015625 : ℚ), (12634744925563859/12233437500000000 : ℚ), (801462445622619/609437500000000 : ℚ)]
        pairLower := ![(5179/12032 : ℚ), (679/1328 : ℚ), (1105/1984 : ℚ)]
        pairUpper := ![(15343/24064 : ℚ), (2615/4192 : ℚ), (2447/3264 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2384006047497/10000000000000 : ℚ),(1192003023749/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2027235783351/5000000000000 : ℚ),(4054471566703/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1026956000853/10000000000000 : ℚ),(513478000427/5000000000000 : ℚ)⟩, ⟨(13076863033/80000000000 : ℚ),(817303939563/5000000000000 : ℚ)⟩, ⟨(2059281166251/10000000000000 : ℚ),(514820291563/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(2966638704933/10000000000000 : ℚ),(1483319352467/5000000000000 : ℚ)⟩, ⟨(21848728211/78125000000 : ℚ),(2796637211009/10000000000000 : ℚ)⟩, ⟨(2296975253623/5000000000000 : ℚ),(4593950507247/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-32501547763129/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (86861153944433/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1493840744865481/4985000000000000 : ℚ), (-5951379701419847/16311250000000000 : ℚ), (-105595650167271/199000000000000 : ℚ)]
        pairSlope := ![(18010915613829/19472656250000 : ℚ), (1042656689877017/1019453125000000 : ℚ), (20394565218507/15546875000000 : ℚ)]
        pairLower := ![(5179/12032 : ℚ), (679/1328 : ℚ), (1105/1984 : ℚ)]
        pairUpper := ![(15343/24064 : ℚ), (2615/4192 : ℚ), (2447/3264 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145096195371/625000000000 : ℚ),(2321539125937/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3948234270201/10000000000000 : ℚ),(1974117135101/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(984571457151/10000000000000 : ℚ),(7691964509/78125000000 : ℚ)⟩, ⟨(1580691700207/10000000000000 : ℚ),(98793231263/625000000000 : ℚ)⟩, ⟨(1999892621339/10000000000000 : ℚ),(99994631067/500000000000 : ℚ)⟩]
        upperPowers := ![⟨(1450313154843/5000000000000 : ℚ),(2900626309687/10000000000000 : ℚ)⟩, ⟨(546284211071/2000000000000 : ℚ),(682855263839/2500000000000 : ℚ)⟩, ⟨(4528251117751/10000000000000 : ℚ),(566031389719/1250000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-105499910861527/200000000000000 : ℚ)]
        slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (258463423575171/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-3774958838615091/8986000000000000 : ℚ), (-29664636999617357/61045000000000000 : ℚ), (-1237655985818494169/1912675000000000000 : ℚ)]
        pairSlope := ![(20062319903771/17550781250000 : ℚ), (4710228542469073/3815312500000000 : ℚ), (695122048299096/466961669921875 : ℚ)]
        pairLower := ![(12227/24064 : ℚ), (1535/2656 : ℚ), (26947/43648 : ℚ)]
        pairUpper := ![(1045/1504 : ℚ), (179/262 : ℚ), (161/204 : ℚ)]
        anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3102938554749/10000000000000 : ℚ),(12411754219/40000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1196589923959/2500000000000 : ℚ),(4786359695837/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1607202694699/10000000000000 : ℚ),(16072026947/100000000000 : ℚ)⟩, ⟨(1137749986309/5000000000000 : ℚ),(2275499972619/10000000000000 : ℚ)⟩, ⟨(543881635341/2000000000000 : ℚ),(1359704088353/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(935373011541/2500000000000 : ℚ),(748298409233/2000000000000 : ℚ)⟩, ⟨(3575112372821/10000000000000 : ℚ),(1787556186411/5000000000000 : ℚ)⟩, ⟨(5277502081089/10000000000000 : ℚ),(527750208109/1000000000000 : ℚ)⟩] }
      { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-42509853029319/80000000000000 : ℚ)]
        slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (20608500894773/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-18943975353557887/44930000000000000 : ℚ), (-179051308020986561/366270000000000000 : ℚ), (-2503803796429286573/3825350000000000000 : ℚ)]
        pairSlope := ![(49826778784761/43876953125000 : ℚ), (14066322133228979/11445937500000000 : ℚ), (44534715364129089/29885546875000000 : ℚ)]
        pairLower := ![(12227/24064 : ℚ), (1535/2656 : ℚ), (26947/43648 : ℚ)]
        pairUpper := ![(1045/1504 : ℚ), (179/262 : ℚ), (161/204 : ℚ)]
        anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3036418073521/10000000000000 : ℚ),(1518209036761/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4683750203357/10000000000000 : ℚ),(2341875101679/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(776851951227/5000000000000 : ℚ),(310740780491/2000000000000 : ℚ)⟩, ⟨(2213965505321/10000000000000 : ℚ),(1106982752661/5000000000000 : ℚ)⟩, ⟨(2654615969893/10000000000000 : ℚ),(1327307984947/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(183699618069/500000000000 : ℚ),(3673992361381/10000000000000 : ℚ)⟩, ⟨(876914583661/2500000000000 : ℚ),(701531666929/2000000000000 : ℚ)⟩, ⟨(1303851729293/2500000000000 : ℚ),(5215406917173/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (5/16 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (1/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/4 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.cell
      { offset := ![(-2927879758319/200000000000000 : ℚ), (-10455423448063/200000000000000 : ℚ), (-17/10 : ℚ), (-15690411191461/200000000000000 : ℚ)]
        slope := ![(27055487819853/200000000000000 : ℚ), (60298612326081/200000000000000 : ℚ), (27/10 : ℚ), (77858570219463/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-93480535800611/3425625000000000 : ℚ), (-6375624247139479/55507500000000000 : ℚ), (-8099683164319367/65230625000000000 : ℚ)]
        pairSlope := ![(26491443658787/107050781250000 : ℚ), (1770869866785737/3469218750000000 : ℚ), (4698495697419927/8153828125000000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (143/472 : ℚ), (107/408 : ℚ)]
        pairUpper := ![(8489/24064 : ℚ), (1181/2656 : ℚ), (4027/7552 : ℚ)]
        anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(307512454353/10000000000000 : ℚ),(153756227177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4614826821/100000000000 : ℚ),(461482682101/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1116640969001/10000000000000 : ℚ),(558320484501/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(720912687217/5000000000000 : ℚ),(288365074887/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(397890806691/10000000000000 : ℚ),(99472701673/2500000000000 : ℚ)⟩, ⟨(269496891007/10000000000000 : ℚ),(2105444461/78125000000 : ℚ)⟩]
        upperPowers := ![⟨(150023584663/2500000000000 : ℚ),(600094338653/10000000000000 : ℚ)⟩, ⟨(1121137638133/10000000000000 : ℚ),(560568819067/5000000000000 : ℚ)⟩, ⟨(183097768111/1000000000000 : ℚ),(1830977681111/10000000000000 : ℚ)⟩] }
      { offset := ![(-1103984539389/80000000000000 : ℚ), (-4036344284697/80000000000000 : ℚ), (-7/4 : ℚ), (-6103031069979/80000000000000 : ℚ)]
        slope := ![(10093572931409/80000000000000 : ℚ), (23032108420739/80000000000000 : ℚ), (11/4 : ℚ), (5992768178881/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-478202953569193/18270000000000000 : ℚ), (-4999118217718889/44406000000000000 : ℚ), (-127453652769942987/1043690000000000000 : ℚ)]
        pairSlope := ![(420480754457/1784179687500 : ℚ), (1718319686059751/3469218750000000 : ℚ), (4580468939347341/8153828125000000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (143/472 : ℚ), (107/408 : ℚ)]
        pairUpper := ![(8489/24064 : ℚ), (1181/2656 : ℚ), (4027/7552 : ℚ)]
        anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1126212133/39062500000 : ℚ),(288310306049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(435930790711/10000000000000 : ℚ),(54491348839/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(261728504781/2500000000000 : ℚ),(8375312153/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1361992767927/10000000000000 : ℚ),(170249095991/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(23426835291/625000000000 : ℚ),(374829364657/10000000000000 : ℚ)⟩, ⟨(63012969861/2500000000000 : ℚ),(50410375889/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3560196613/62500000000 : ℚ),(569631458081/10000000000000 : ℚ)⟩, ⟨(538307001311/5000000000000 : ℚ),(1076614002623/10000000000000 : ℚ)⟩, ⟨(1774308090593/10000000000000 : ℚ),(887154045297/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-28076088398179/200000000000000 : ℚ)]
        slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (112309182136881/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-115479586953161/1591875000000000 : ℚ), (-405622322620789/2181562500000000 : ℚ), (-953124768704509/4774900000000000 : ℚ)]
        pairSlope := ![(20252609122901/49746093750000 : ℚ), (1490767518429779/2181562500000000 : ℚ), (5563311458595789/7460781250000000 : ℚ)]
        pairLower := ![(7/32 : ℚ), (713/1888 : ℚ), (557/1632 : ℚ)]
        pairUpper := ![(5179/12032 : ℚ), (679/1328 : ℚ), (2225/3776 : ℚ)]
        anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(825767305827/10000000000000 : ℚ),(206441826457/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2079799669201/10000000000000 : ℚ),(1039899834601/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(180333481151/2500000000000 : ℚ),(144266784921/2000000000000 : ℚ)⟩, ⟨(548863827753/10000000000000 : ℚ),(274431913877/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1026956000853/10000000000000 : ℚ),(513478000427/5000000000000 : ℚ)⟩, ⟨(13076863033/80000000000 : ℚ),(817303939563/5000000000000 : ℚ)⟩, ⟨(1198877154587/5000000000000 : ℚ),(95910172367/400000000000 : ℚ)⟩] }
      { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-11038943962729/80000000000000 : ℚ)]
        slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (43690397358641/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1798702620614159/25470000000000000 : ℚ), (-1283187699770227/6981000000000000 : ℚ), (-94458727569263617/477490000000000000 : ℚ)]
        pairSlope := ![(39081113676979/99492187500000 : ℚ), (1458714961575043/2181562500000000 : ℚ), (136535968303641/186519531250000 : ℚ)]
        pairLower := ![(7/32 : ℚ), (713/1888 : ℚ), (557/1632 : ℚ)]
        pairUpper := ![(5179/12032 : ℚ), (679/1328 : ℚ), (2225/3776 : ℚ)]
        anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98561999667/1250000000000 : ℚ),(788495997337/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(397185430533/2000000000000 : ℚ),(992963576333/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(13741075643/200000000000 : ℚ),(687053782151/10000000000000 : ℚ)⟩, ⟨(260070663953/5000000000000 : ℚ),(520141327907/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(984571457151/10000000000000 : ℚ),(7691964509/78125000000 : ℚ)⟩, ⟨(1580691700207/10000000000000 : ℚ),(98793231263/625000000000 : ℚ)⟩, ⟨(1167587900933/5000000000000 : ℚ),(2335175801867/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 0 (3/8 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-47504176756941/200000000000000 : ℚ), (-17/10 : ℚ), (-37455469358269/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (31278768253749/40000000000000 : ℚ), (27/10 : ℚ), (134657778953097/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-366063786546609/3490000000000000 : ℚ), (-5134845744800829/39398000000000000 : ℚ), (-15678564051002881/45578000000000000 : ℚ)]
          pairSlope := ![(6946722521527/13632812500000 : ℚ), (3356511500238173/6155937500000000 : ℚ), (911736650252079/890195312500000 : ℚ)]
          pairLower := ![(3065/12032 : ℚ), (179/536 : ℚ), (243/544 : ℚ)]
          pairUpper := ![(5857/12032 : ℚ), (1181/2656 : ℚ), (11769/17344 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(34929541733/250000000000 : ℚ),(1397181669321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17212991433/156250000000 : ℚ),(1101631451713/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2896182245717/10000000000000 : ℚ),(1448091122859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(498732514641/2000000000000 : ℚ),(1246831286603/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(249143849343/10000000000000 : ℚ),(1946436323/78125000000 : ℚ)⟩, ⟨(6469463463/125000000000 : ℚ),(517557077041/10000000000000 : ℚ)⟩, ⟨(567531424803/5000000000000 : ℚ),(1135062849607/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1431564704071/10000000000000 : ℚ),(178945588009/1250000000000 : ℚ)⟩, ⟨(1121137638133/10000000000000 : ℚ),(560568819067/5000000000000 : ℚ)⟩, ⟨(350989241397/1000000000000 : ℚ),(3509892413971/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-18860459289459/80000000000000 : ℚ), (-7/4 : ℚ), (-14805541441177/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (61435573579039/80000000000000 : ℚ), (11/4 : ℚ), (52664783102899/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2869817336891853/27920000000000000 : ℚ), (-25213555484231697/196990000000000000 : ℚ), (-4901470443895983/14243125000000000 : ℚ)]
          pairSlope := ![(53968781795371/109062500000000 : ℚ), (1631247799287841/3077968750000000 : ℚ), (2167372008067787/2136468750000000 : ℚ)]
          pairLower := ![(3065/12032 : ℚ), (179/536 : ℚ), (243/544 : ℚ)]
          pairUpper := ![(5857/12032 : ℚ), (1181/2656 : ℚ), (11769/17344 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1347175663531/10000000000000 : ℚ),(336793915883/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16524041787/156250000000 : ℚ),(1057538674369/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(1396263035887/5000000000000 : ℚ),(111701042871/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(598463444351/2500000000000 : ℚ),(478770755481/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9307108873/400000000000 : ℚ),(116338860913/5000000000000 : ℚ)⟩, ⟨(24496986783/500000000000 : ℚ),(489939735661/10000000000000 : ℚ)⟩, ⟨(1090235396837/10000000000000 : ℚ),(545117698419/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(690474837459/5000000000000 : ℚ),(1380949674919/10000000000000 : ℚ)⟩, ⟨(538307001311/5000000000000 : ℚ),(1076614002623/10000000000000 : ℚ)⟩, ⟨(1721247505271/5000000000000 : ℚ),(3442495010543/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-64735931103107/200000000000000 : ℚ), (-17/10 : ℚ), (-53739225803669/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (190042368139449/200000000000000 : ℚ), (27/10 : ℚ), (169021660368699/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-9034675987501201/51445000000000000 : ℚ), (-2403917936579951/11786875000000000 : ℚ), (-181279829114830397/415070000000000000 : ℚ)]
          pairSlope := ![(68361278942691/100478515625000 : ℚ), (169397638561133/235737500000000 : ℚ), (1908739646318081/1621367187500000 : ℚ)]
          pairLower := ![(16103/48128 : ℚ), (869/2144 : ℚ), (1101/2176 : ℚ)]
          pairUpper := ![(3299/6016 : ℚ), (679/1328 : ℚ), (6219/8672 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(1903997973619/10000000000000 : ℚ),(95199898681/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(395141366203/2500000000000 : ℚ),(1580565464813/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(3519303113693/10000000000000 : ℚ),(1759651556847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195626921723/625000000000 : ℚ),(3130030747569/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(65025582989/1250000000000 : ℚ),(520204663913/10000000000000 : ℚ)⟩, ⟨(4365324089/50000000000 : ℚ),(873064817801/10000000000000 : ℚ)⟩, ⟨(794541818063/5000000000000 : ℚ),(1589083636127/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(394939992113/2000000000000 : ℚ),(987349980283/5000000000000 : ℚ)⟩, ⟨(13076863033/80000000000 : ℚ),(817303939563/5000000000000 : ℚ)⟩, ⟨(509370148403/1250000000000 : ℚ),(162998447489/400000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-25849670280501/80000000000000 : ℚ), (-7/4 : ℚ), (-21384727391689/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (75082693666651/80000000000000 : ℚ), (11/4 : ℚ), (66547918929613/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17859699610679781/102890000000000000 : ℚ), (-4760125381115729/23573750000000000 : ℚ), (-22762466223548513/51883750000000000 : ℚ)]
          pairSlope := ![(33458576673337/50239257812500 : ℚ), (1037366573880951/1473359375000000 : ℚ), (11388096088116287/9728203125000000 : ℚ)]
          pairLower := ![(16103/48128 : ℚ), (869/2144 : ℚ), (1101/2176 : ℚ)]
          pairUpper := ![(3299/6016 : ℚ), (679/1328 : ℚ), (6219/8672 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(923202510017/5000000000000 : ℚ),(369281004007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190935065997/1250000000000 : ℚ),(1527480527977/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(85321242803/250000000000 : ℚ),(3412849712121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3024905405891/10000000000000 : ℚ),(756226351473/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(123123144651/2500000000000 : ℚ),(98498515721/2000000000000 : ℚ)⟩, ⟨(834519016243/10000000000000 : ℚ),(208629754061/2500000000000 : ℚ)⟩, ⟨(767932735609/5000000000000 : ℚ),(1535865471219/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(958130899373/5000000000000 : ℚ),(1916261798747/10000000000000 : ℚ)⟩, ⟨(1580691700207/10000000000000 : ℚ),(98793231263/625000000000 : ℚ)⟩, ⟨(4007776929459/10000000000000 : ℚ),(200388846473/500000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-47504176756941/200000000000000 : ℚ), (-17/10 : ℚ), (-31872708628507/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (31278768253749/40000000000000 : ℚ), (27/10 : ℚ), (121645698846903/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1463572674692677/17330000000000000 : ℚ), (-148398596903409/1471250000000000 : ℚ), (-854431213963079891/2341690000000000000 : ℚ)]
          pairSlope := ![(45209153621837/101542968750000 : ℚ), (1878362865913877/4045937500000000 : ℚ), (7759278834430571/7317781250000000 : ℚ)]
          pairLower := ![(15/64 : ℚ), (143/472 : ℚ), (3989/8672 : ℚ)]
          pairUpper := ![(10839/24064 : ℚ), (869/2144 : ℚ), (2601/3776 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(34929541733/250000000000 : ℚ),(1397181669321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(937432606719/10000000000000 : ℚ),(91546153/976562500 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2896182245717/10000000000000 : ℚ),(1448091122859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1126349063397/5000000000000 : ℚ),(450539625359/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19895757079/1000000000000 : ℚ),(198957570791/10000000000000 : ℚ)⟩, ⟨(397890806691/10000000000000 : ℚ),(99472701673/2500000000000 : ℚ)⟩, ⟨(122860101907/1000000000000 : ℚ),(1228601019071/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1160854456361/10000000000000 : ℚ),(580427228181/5000000000000 : ℚ)⟩, ⟨(4365324089/50000000000 : ℚ),(873064817801/10000000000000 : ℚ)⟩, ⟨(731008766853/2000000000000 : ℚ),(1827521917133/5000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-18860459289459/80000000000000 : ℚ), (-7/4 : ℚ), (-12561165684029/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (61435573579039/80000000000000 : ℚ), (11/4 : ℚ), (47433757788967/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-714276707226409/8665000000000000 : ℚ), (-1160384583927819/11770000000000000 : ℚ), (-213910669761874113/585422500000000000 : ℚ)]
          pairSlope := ![(7288419402327/16923828125000 : ℚ), (1817153192723411/4045937500000000 : ℚ), (19232681663918881/18294453125000000 : ℚ)]
          pairLower := ![(15/64 : ℚ), (143/472 : ℚ), (3989/8672 : ℚ)]
          pairUpper := ![(10839/24064 : ℚ), (869/2144 : ℚ), (2601/3776 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1347175663531/10000000000000 : ℚ),(336793915883/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(448613060143/5000000000000 : ℚ),(897226120287/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(1396263035887/5000000000000 : ℚ),(111701042871/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1078039949749/5000000000000 : ℚ),(2156079899499/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(185035915813/10000000000000 : ℚ),(92517957907/5000000000000 : ℚ)⟩, ⟨(23426835291/625000000000 : ℚ),(374829364657/10000000000000 : ℚ)⟩, ⟨(236362244411/2000000000000 : ℚ),(147726402757/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1115472435259/10000000000000 : ℚ),(55773621763/500000000000 : ℚ)⟩, ⟨(834519016243/10000000000000 : ℚ),(208629754061/2500000000000 : ℚ)⟩, ⟨(3587550375713/10000000000000 : ℚ),(1793775187857/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-64735931103107/200000000000000 : ℚ), (-17/10 : ℚ), (-9490918472659/40000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (190042368139449/200000000000000 : ℚ), (27/10 : ℚ), (156291039167103/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-601958832512931/4010000000000000 : ℚ), (-10563090409601193/62635000000000000 : ℚ), (-15623007744919563/34107760000000000 : ℚ)]
          pairSlope := ![(28938964785329/46992187500000 : ℚ), (2495901153816303/3914687500000000 : ℚ), (20171894650983977/16654179687500000 : ℚ)]
          pairLower := ![(81/256 : ℚ), (713/1888 : ℚ), (17963/34688 : ℚ)]
          pairUpper := ![(6213/12032 : ℚ), (511/1072 : ℚ), (1371/1888 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(1903997973619/10000000000000 : ℚ),(95199898681/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1395723304801/10000000000000 : ℚ),(697861652401/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(3519303113693/10000000000000 : ℚ),(1759651556847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1447139251547/5000000000000 : ℚ),(578855700619/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(180333481151/2500000000000 : ℚ),(144266784921/2000000000000 : ℚ)⟩, ⟨(21147009399/125000000000 : ℚ),(1691760751921/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(335761988033/2000000000000 : ℚ),(839404970083/5000000000000 : ℚ)⟩, ⟨(270545618911/2000000000000 : ℚ),(338182023639/2500000000000 : ℚ)⟩, ⟨(2107491149053/5000000000000 : ℚ),(4214982298107/10000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-25849670280501/80000000000000 : ℚ), (-7/4 : ℚ), (-753616342347/3200000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (75082693666651/80000000000000 : ℚ), (11/4 : ℚ), (61394002892981/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-593234276241669/4010000000000000 : ℚ), (-20843075227637583/125270000000000000 : ℚ), (-981678974754829489/2131735000000000000 : ℚ)]
          pairSlope := ![(9414779897911/15664062500000 : ℚ), (60923495071597/97867187500000 : ℚ), (20074852535193701/16654179687500000 : ℚ)]
          pairLower := ![(81/256 : ℚ), (713/1888 : ℚ), (17963/34688 : ℚ)]
          pairUpper := ![(6213/12032 : ℚ), (511/1072 : ℚ), (1371/1888 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(923202510017/5000000000000 : ℚ),(369281004007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53829738739/400000000000 : ℚ),(336435867119/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(85321242803/250000000000 : ℚ),(3412849712121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(558127299027/2000000000000 : ℚ),(87207390473/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(13741075643/200000000000 : ℚ),(687053782151/10000000000000 : ℚ)⟩, ⟨(1637000928623/10000000000000 : ℚ),(102312558039/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1624238155799/10000000000000 : ℚ),(8121190779/50000000000 : ℚ)⟩, ⟨(130353235611/1000000000000 : ℚ),(1303532356111/10000000000000 : ℚ)⟩, ⟨(4148083865041/10000000000000 : ℚ),(2074041932521/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-45302055459947/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (151789080992553/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-849582501265529/5883750000000000 : ℚ), (-27476653993684609/98415000000000000 : ℚ), (-51331505433633249/173254000000000000 : ℚ)]
        pairSlope := ![(13801481668063/22983398437500 : ℚ), (5393214226527431/6150937500000000 : ℚ), (3160544585094483/3383867187500000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (427/944 : ℚ), (343/816 : ℚ)]
        pairUpper := ![(12227/24064 : ℚ), (1535/2656 : ℚ), (4873/7552 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1332413395879/10000000000000 : ℚ),(33310334897/250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2810908907269/10000000000000 : ℚ),(281090890727/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(234833944839/2000000000000 : ℚ),(293542431049/2500000000000 : ℚ)⟩, ⟨(120403942727/1250000000000 : ℚ),(963231541817/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1607202694699/10000000000000 : ℚ),(16072026947/100000000000 : ℚ)⟩, ⟨(1137749986309/5000000000000 : ℚ),(2275499972619/10000000000000 : ℚ)⟩, ⟨(306395908259/1000000000000 : ℚ),(3063959082591/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-17970354189267/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (59574315829479/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-26772796908881/188280000000000 : ℚ), (-13681801058295061/49207500000000000 : ℚ), (-256061801823215891/866270000000000000 : ℚ)]
        pairSlope := ![(10768049796607/18386718750000 : ℚ), (2657748874194773/3075468750000000 : ℚ), (6244247467693281/6767734375000000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (427/944 : ℚ), (343/816 : ℚ)]
        pairUpper := ![(12227/24064 : ℚ), (1535/2656 : ℚ), (4873/7552 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1283596727803/10000000000000 : ℚ),(320899181951/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1353961723397/5000000000000 : ℚ),(541584689359/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1128505479103/10000000000000 : ℚ),(17632898111/156250000000 : ℚ)⟩, ⟨(461191078899/5000000000000 : ℚ),(922382157799/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(776851951227/5000000000000 : ℚ),(310740780491/2000000000000 : ℚ)⟩, ⟨(2213965505321/10000000000000 : ℚ),(1106982752661/5000000000000 : ℚ)⟩, ⟨(2997572409607/10000000000000 : ℚ),(374696551201/1250000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-68008601412473/200000000000000 : ℚ)]
        slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (196036130300769/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-667847473299079/2700000000000000 : ℚ), (-73143369695623259/184230000000000000 : ℚ), (-80888564647261019/194390000000000000 : ℚ)]
        pairSlope := ![(69618666241723/84375000000000 : ℚ), (6274932382832123/5757187500000000 : ℚ), (346377462465453/303734375000000 : ℚ)]
        pairLower := ![(13/32 : ℚ), (995/1888 : ℚ), (815/1632 : ℚ)]
        pairUpper := ![(881/1504 : ℚ), (107/166 : ℚ), (331/472 : ℚ)]
        anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1000126491359/5000000000000 : ℚ),(2000252982719/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3630298709273/10000000000000 : ℚ),(1815149354637/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1773850215671/10000000000000 : ℚ),(221731276959/1250000000000 : ℚ)⟩, ⟨(766921884939/5000000000000 : ℚ),(1533843769879/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(294968614203/1250000000000 : ℚ),(18877991309/80000000000 : ℚ)⟩, ⟨(305523318133/1000000000000 : ℚ),(3055233181331/10000000000000 : ℚ)⟩, ⟨(1918060012109/5000000000000 : ℚ),(3836120024219/10000000000000 : ℚ)⟩] }
      { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-1087251666397/3200000000000 : ℚ)]
        slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (15504300101763/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-663887898314461/2700000000000000 : ℚ), (-73310779181196229/184230000000000000 : ℚ), (-4058935193642857/9719500000000000 : ℚ)]
        pairSlope := ![(68510537153737/84375000000000 : ℚ), (622378182322039/575718750000000 : ℚ), (430127396077371/379667968750000 : ℚ)]
        pairLower := ![(13/32 : ℚ), (995/1888 : ℚ), (815/1632 : ℚ)]
        pairUpper := ![(881/1504 : ℚ), (107/166 : ℚ), (331/472 : ℚ)]
        anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38830416657/200000000000 : ℚ),(1941520832851/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1761852284291/5000000000000 : ℚ),(3523704568583/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(858970015563/5000000000000 : ℚ),(1717940031127/10000000000000 : ℚ)⟩, ⟨(1481504583299/10000000000000 : ℚ),(14815045833/100000000000 : ℚ)⟩]
        upperPowers := ![⟨(1148741214013/5000000000000 : ℚ),(2297482428027/10000000000000 : ℚ)⟩, ⟨(747219427999/2500000000000 : ℚ),(2988877711997/10000000000000 : ℚ)⟩, ⟨(3768655908403/10000000000000 : ℚ),(942163977101/2500000000000 : ℚ)⟩] }
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 0 (3/8 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-73885143149237/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (206537327764191/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6320976571268807/23525000000000000 : ℚ), (-26950119896383737/90095000000000000 : ℚ), (-50800099754999171/93590000000000000 : ℚ)]
          pairSlope := ![(40067722148743/45947265625000 : ℚ), (5131534413908343/5630937500000000 : ℚ), (734507859733859/548378906250000 : ℚ)]
          pairLower := ![(9973/24064 : ℚ), (511/1072 : ℚ), (615/1088 : ℚ)]
          pairUpper := ![(7339/12032 : ℚ), (1535/2656 : ℚ), (13107/17344 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(543273111391/2500000000000 : ℚ),(434618489113/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1912382664483/5000000000000 : ℚ),(3824765328967/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(927121388651/10000000000000 : ℚ),(231780347163/2500000000000 : ℚ)⟩, ⟨(270545618911/2000000000000 : ℚ),(338182023639/2500000000000 : ℚ)⟩, ⟨(1714568269/8000000000 : ℚ),(2143210336251/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2632130841789/10000000000000 : ℚ),(263213084179/1000000000000 : ℚ)⟩, ⟨(1137749986309/5000000000000 : ℚ),(2275499972619/10000000000000 : ℚ)⟩, ⟨(2347069218021/5000000000000 : ℚ),(4694138436043/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-29575351040589/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (81799593432689/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-39335534240457/147031250000000 : ℚ), (-53740052790208177/180190000000000000 : ℚ), (-2927134987425101/5348000000000000 : ℚ)]
          pairSlope := ![(987405960197/1148681640625 : ℚ), (5062918742762371/5630937500000000 : ℚ), (558524936420257/417812500000000 : ℚ)]
          pairLower := ![(9973/24064 : ℚ), (511/1072 : ℚ), (615/1088 : ℚ)]
          pairUpper := ![(7339/12032 : ℚ), (1535/2656 : ℚ), (13107/17344 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1056262537163/5000000000000 : ℚ),(2112525074327/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3718163337849/10000000000000 : ℚ),(74363266757/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(887175419119/10000000000000 : ℚ),(11089692739/125000000000 : ℚ)⟩, ⟨(130353235611/1000000000000 : ℚ),(1303532356111/10000000000000 : ℚ)⟩, ⟨(1041470829857/5000000000000 : ℚ),(416588331943/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2567866415199/10000000000000 : ℚ),(3209833019/12500000000 : ℚ)⟩, ⟨(2213965505321/10000000000000 : ℚ),(1106982752661/5000000000000 : ℚ)⟩, ⟨(925771039337/2000000000000 : ℚ),(2314427598343/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-98225772149129/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (247094910408231/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-16483192263168067/42655000000000000 : ℚ), (-71823435197845087/171790000000000000 : ℚ), (-44229772860265369/66730000000000000 : ℚ)]
          pairSlope := ![(90277456973407/83310546875000 : ℚ), (3013338416955087/2684218750000000 : ℚ), (236240010815021/156398437500000 : ℚ)]
          pairLower := ![(23789/48128 : ℚ), (1175/2144 : ℚ), (1359/2176 : ℚ)]
          pairUpper := ![(505/752 : ℚ), (107/166 : ℚ), (861/1084 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1444496649251/5000000000000 : ℚ),(2888993298503/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2287915837113/5000000000000 : ℚ),(4575831674227/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(372976622931/2500000000000 : ℚ),(59676259669/400000000000 : ℚ)⟩, ⟨(492873354049/2500000000000 : ℚ),(1971493416197/10000000000000 : ℚ)⟩, ⟨(342470828/1220703125 : ℚ),(2805521022977/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(682540689721/2000000000000 : ℚ),(1706351724303/5000000000000 : ℚ)⟩, ⟨(305523318133/1000000000000 : ℚ),(3055233181331/10000000000000 : ℚ)⟩, ⟨(2684722801563/5000000000000 : ℚ),(5369445603127/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-39526503163809/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (98379938272319/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-16517661495109831/42655000000000000 : ℚ), (-72050928535665633/171790000000000000 : ℚ), (-111895370659416353/166825000000000000 : ℚ)]
          pairSlope := ![(89543150533717/83310546875000 : ℚ), (5982441166036889/5368437500000000 : ℚ), (11829428265165559/7819921875000000 : ℚ)]
          pairLower := ![(23789/48128 : ℚ), (1175/2144 : ℚ), (1359/2176 : ℚ)]
          pairUpper := ![(505/752 : ℚ), (107/166 : ℚ), (861/1084 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(705830413639/2500000000000 : ℚ),(2823321654557/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2235907688007/5000000000000 : ℚ),(894363075203/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(720129374853/5000000000000 : ℚ),(1440258749707/10000000000000 : ℚ)⟩, ⟨(1913092571547/10000000000000 : ℚ),(478273142887/2500000000000 : ℚ)⟩, ⟨(685064659911/2500000000000 : ℚ),(548051727929/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3345432165317/10000000000000 : ℚ),(1672716082659/5000000000000 : ℚ)⟩, ⟨(747219427999/2500000000000 : ℚ),(2988877711997/10000000000000 : ℚ)⟩, ⟨(5307966098981/10000000000000 : ℚ),(2653983049491/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-67127212273867/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (194432617661607/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3528578221943727/14750000000000000 : ℚ), (-15702797079036123/60535000000000000 : ℚ), (-1083770110443990693/1921780000000000000 : ℚ)]
          pairSlope := ![(34986619629557/43212890625000 : ℚ), (3151820554479953/3783437500000000 : ℚ), (41159525136233999/30027812500000000 : ℚ)]
          pairLower := ![(51/128 : ℚ), (427/944 : ℚ), (9985/17344 : ℚ)]
          pairUpper := ![(14013/24064 : ℚ), (1175/2144 : ℚ), (2883/3776 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1974329772759/10000000000000 : ℚ),(49358244319/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(360060403077/1000000000000 : ℚ),(3600604030771/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(234833944839/2000000000000 : ℚ),(293542431049/2500000000000 : ℚ)⟩, ⟨(2251836071773/10000000000000 : ℚ),(1125918035887/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(58060520789/250000000000 : ℚ),(2322420831561/10000000000000 : ℚ)⟩, ⟨(492873354049/2500000000000 : ℚ),(1971493416197/10000000000000 : ℚ)⟩, ⟨(301629761429/625000000000 : ℚ),(965215236573/2000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-26822542799497/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (76868828209107/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1752844074507539/7375000000000000 : ℚ), (-3903711052493583/15133750000000000 : ℚ), (-1093577125978063841/1921780000000000000 : ℚ)]
          pairSlope := ![(5735291282183/7202148437500 : ℚ), (775368194107783/945859375000000 : ℚ), (41105865789310883/30027812500000000 : ℚ)]
          pairLower := ![(51/128 : ℚ), (427/944 : ℚ), (9985/17344 : ℚ)]
          pairUpper := ![(14013/24064 : ℚ), (1175/2144 : ℚ), (2883/3776 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(239486989281/1250000000000 : ℚ),(1915895914249/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(873509411467/2500000000000 : ℚ),(3494037645869/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(1128505479103/10000000000000 : ℚ),(17632898111/156250000000 : ℚ)⟩, ⟨(2190517423637/10000000000000 : ℚ),(1095258711819/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2260471748217/10000000000000 : ℚ),(1130235874109/5000000000000 : ℚ)⟩, ⟨(1913092571547/10000000000000 : ℚ),(478273142887/2500000000000 : ℚ)⟩, ⟨(1190350379571/2500000000000 : ℚ),(952280303657/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-91275766053843/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (235937800157463/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2385851854331309/6730000000000000 : ℚ), (-21960185962190843/58435000000000000 : ℚ), (-2338946182832147519/3423650000000000000 : ℚ)]
          pairSlope := ![(8087589847451/7886718750000 : ℚ), (383359819527787/365218750000000 : ℚ), (20576749873465521/13373632812500000 : ℚ)]
          pairLower := ![(123/256 : ℚ), (995/1888 : ℚ), (21977/34688 : ℚ)]
          pairUpper := ![(975/1504 : ℚ), (83/134 : ℚ), (189/236 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2684581354523/10000000000000 : ℚ),(671145338631/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2184609260717/5000000000000 : ℚ),(873843704287/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1773850215671/10000000000000 : ℚ),(221731276959/1250000000000 : ℚ)⟩, ⟨(1458144966509/5000000000000 : ℚ),(2916289933019/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1551362569633/5000000000000 : ℚ),(3102725139267/10000000000000 : ℚ)⟩, ⟨(2743644851461/10000000000000 : ℚ),(1371822425731/5000000000000 : ℚ)⟩, ⟨(1372538299549/2500000000000 : ℚ),(5490153198197/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-36679908647113/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (93810205427323/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2386970197165107/6730000000000000 : ℚ), (-343535298999227/913046875000000 : ℚ), (-592043682507332767/855912500000000000 : ℚ)]
          pairSlope := ![(80086850460323/78867187500000 : ℚ), (3797944644749001/3652187500000000 : ℚ), (20618073633818907/13373632812500000 : ℚ)]
          pairLower := ![(123/256 : ℚ), (995/1888 : ℚ), (21977/34688 : ℚ)]
          pairUpper := ![(975/1504 : ℚ), (83/134 : ℚ), (189/236 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(327499184349/1250000000000 : ℚ),(2619993474793/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(533012530837/1250000000000 : ℚ),(4264100246697/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(858970015563/5000000000000 : ℚ),(1717940031127/10000000000000 : ℚ)⟩, ⟨(2850494163189/10000000000000 : ℚ),(285049416319/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(151810268297/500000000000 : ℚ),(3036205365941/10000000000000 : ℚ)⟩, ⟨(2678715301743/10000000000000 : ℚ),(167419706359/625000000000 : ℚ)⟩, ⟨(1085905290423/2000000000000 : ℚ),(1357381613029/2500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,1/8,0] : Fin 4 → ℝ) i) ((![1/2,1,1/2,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![0,1,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,1,1/2,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,1,1/2,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace2Part008
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,1/8,0] : Fin 4 → ℝ) i) ((![1/2,1,1/2,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  exact HlawkaHalfMinSixRelativeFace2Part008.checkedPacket

#print axioms solution
