-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p004
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T23:40:33.569149+00:00
-- url     : https://prove2.me/submissions/7e7cf7d9-77b4-4179-a9e3-d680fc6eb260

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
namespace HlawkaHalfMinSixRelativeFace0Part008
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/8 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 2 (1/8 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 2 (1/8 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 1 (1/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-203177802060093/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (390487288022649/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-692263837586747/32050000000000000 : ℚ), (-7076433711019449/6252500000000000 : ℚ), (-6824125868777297/4870000000000000 : ℚ)]
          pairSlope := ![(355120146889291/1001562500000000 : ℚ), (2615686388125893/1250500000000000 : ℚ), (91103424748839/38046875000000 : ℚ)]
          pairLower := ![(1/16 : ℚ), (199/239 : ℚ), (5361/6016 : ℚ)]
          pairUpper := ![(3659/7264 : ℚ), (167/188 : ℚ), (731/752 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46686075841/78125000000 : ℚ),(5975817707649/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7231246074493/10000000000000 : ℚ),(3615623037247/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(6098583490463/10000000000000 : ℚ),(190580734077/312500000000 : ℚ)⟩, ⟨(7325420256279/10000000000000 : ℚ),(183135506407/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1570014812119/10000000000000 : ℚ),(39250370303/250000000000 : ℚ)⟩, ⟨(907858767571/1250000000000 : ℚ),(7262870140569/10000000000000 : ℚ)⟩, ⟨(289493468613/312500000000 : ℚ),(9263790995617/10000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-82867566703541/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (31515559893367/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-670895397072717/32050000000000000 : ℚ), (-1807515341291093/1563125000000000 : ℚ), (-7000042616171093/4870000000000000 : ℚ)]
          pairSlope := ![(343272405569211/1001562500000000 : ℚ), (6610595650054109/3126250000000000 : ℚ), (92465945641367/38046875000000 : ℚ)]
          pairLower := ![(1/16 : ℚ), (199/239 : ℚ), (5361/6016 : ℚ)]
          pairUpper := ![(3659/7264 : ℚ), (167/188 : ℚ), (731/752 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2959555953697/5000000000000 : ℚ),(1183822381479/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1790656812123/2500000000000 : ℚ),(7162627248493/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(6042988009463/10000000000000 : ℚ),(755373501183/1250000000000 : ℚ)⟩, ⟨(7283320880043/10000000000000 : ℚ),(1820830220011/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1517096052893/10000000000000 : ℚ),(758548026447/5000000000000 : ℚ)⟩, ⟨(7219983585009/10000000000000 : ℚ),(721998358501/1000000000000 : ℚ)⟩, ⟨(2312670356401/2500000000000 : ℚ),(1850136285121/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-227650167189991/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (419474329009983/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-16411297488609/128750000000000 : ℚ), (-7076433711019449/6252500000000000 : ℚ), (-4034027167097/2558593750000 : ℚ)]
          pairSlope := ![(2648215948531/4023437500000 : ℚ), (2615686388125893/1250500000000000 : ℚ), (6592620917097/2558593750000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (199/239 : ℚ), (11377/12032 : ℚ)]
          pairUpper := ![(143/227 : ℚ), (167/188 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1339118630529/2000000000000 : ℚ),(3347796576323/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3884021564907/5000000000000 : ℚ),(1553608625963/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(6098583490463/10000000000000 : ℚ),(190580734077/312500000000 : ℚ)⟩, ⟨(8597314698489/10000000000000 : ℚ),(859731469849/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2871689542983/10000000000000 : ℚ),(358961192873/1250000000000 : ℚ)⟩, ⟨(907858767571/1250000000000 : ℚ),(7262870140569/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-93044555108411/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (33926431082929/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-46981201762351/373375000000000 : ℚ), (-1807515341291093/1563125000000000 : ℚ), (-20734806066201/12792968750000 : ℚ)]
          pairSlope := ![(120448045210587/186687500000000 : ℚ), (6610595650054109/3126250000000000 : ℚ), (33527774816201/12792968750000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (199/239 : ℚ), (11377/12032 : ℚ)]
          pairUpper := ![(143/227 : ℚ), (167/188 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6646039650599/10000000000000 : ℚ),(33230198253/50000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7710552518847/10000000000000 : ℚ),(120477383107/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(6042988009463/10000000000000 : ℚ),(755373501183/1250000000000 : ℚ)⟩, ⟨(8573286178033/10000000000000 : ℚ),(4286643089017/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2806099043599/10000000000000 : ℚ),(7015247609/25000000000 : ℚ)⟩, ⟨(7219983585009/10000000000000 : ℚ),(721998358501/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-192444975260929/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (75473888521689/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1167549759620267/25580312500000000 : ℚ), (-6630059879417251/5990000000000000 : ℚ), (-10584535221381193/8010000000000000 : ℚ)]
          pairSlope := ![(697195293637257/1598769531250000 : ℚ), (12356404451334647/5990000000000000 : ℚ), (7227306379943/3128906250000 : ℚ)]
          pairLower := ![(201/1816 : ℚ), (281/341 : ℚ), (2593/3008 : ℚ)]
          pairUpper := ![(2267/4192 : ℚ), (211/239 : ℚ), (23147/24064 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2830073165601/5000000000000 : ℚ),(5660146331203/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6988323011267/10000000000000 : ℚ),(1747080752817/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26243187039/10000000000000 : ℚ),(164019919/62500000000 : ℚ)⟩, ⟨(5930212289023/10000000000000 : ℚ),(11582445877/19531250000 : ℚ)⟩, ⟨(3348780278943/5000000000000 : ℚ),(6697560557887/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1901873663919/10000000000000 : ℚ),(23773420799/125000000000 : ℚ)⟩, ⟨(7143125767847/10000000000000 : ℚ),(892890720981/1250000000000 : ℚ)⟩, ⟨(9004147700421/10000000000000 : ℚ),(4502073850211/5000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-78411259380563/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (152131233219647/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-182152208623337453/4092850000000000000 : ℚ), (-5416980870847473/4792000000000000 : ℚ), (-16268815999989379/12015000000000000 : ℚ)]
          pairSlope := ![(27072543604388247/63950781250000000 : ℚ), (49944809251571729/23960000000000000 : ℚ), (13739537392681/5866699218750 : ℚ)]
          pairLower := ![(201/1816 : ℚ), (281/341 : ℚ), (2593/3008 : ℚ)]
          pairUpper := ![(2267/4192 : ℚ), (211/239 : ℚ), (23147/24064 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5600804241467/10000000000000 : ℚ),(1400201060367/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3457528027719/5000000000000 : ℚ),(6915056055439/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2350826547/1000000000000 : ℚ),(23508265471/10000000000000 : ℚ)⟩, ⟨(5873105976843/10000000000000 : ℚ),(1468276494211/2500000000000 : ℚ)⟩, ⟨(1329605732889/2000000000000 : ℚ),(3324014332223/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(461076709983/2500000000000 : ℚ),(1844306839933/10000000000000 : ℚ)⟩, ⟨(1419752101277/2000000000000 : ℚ),(3549380253193/5000000000000 : ℚ)⟩, ⟨(8986673327029/10000000000000 : ℚ),(898667332703/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-223762268678307/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (414949317975963/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-23263735297660097/115488125000000000 : ℚ), (-6630059879417251/5990000000000000 : ℚ), (-25033680887807/16210937500000 : ℚ)]
          pairSlope := ![(11762807713083141/14436015625000000 : ℚ), (12356404451334647/5990000000000000 : ℚ), (41244618387807/16210937500000 : ℚ)]
          pairLower := ![(1057/3632 : ℚ), (281/341 : ℚ), (5601/6016 : ℚ)]
          pairUpper := ![(89/131 : ℚ), (211/239 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6581243196419/10000000000000 : ℚ),(329062159821/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120066353581/156250000000 : ℚ),(1536849325837/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(71390215643/2000000000000 : ℚ),(44618884777/1250000000000 : ℚ)⟩, ⟨(5930212289023/10000000000000 : ℚ),(11582445877/19531250000 : ℚ)⟩, ⟨(8244909855837/10000000000000 : ℚ),(4122454927919/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩, ⟨(7143125767847/10000000000000 : ℚ),(892890720981/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-91426334340303/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (167748756049347/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-23111982755172991/115488125000000000 : ℚ), (-5416980870847473/4792000000000000 : ℚ), (-51449803708053/32421875000000 : ℚ)]
          pairSlope := ![(4636661081497333/5774406250000000 : ℚ), (49944809251571729/23960000000000000 : ℚ), (83871678708053/32421875000000 : ℚ)]
          pairLower := ![(1057/3632 : ℚ), (281/341 : ℚ), (5601/6016 : ℚ)]
          pairUpper := ![(89/131 : ℚ), (211/239 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6530452452877/10000000000000 : ℚ),(3265226226439/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1906235864197/2500000000000 : ℚ),(7624943456789/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(335587020683/10000000000000 : ℚ),(83896755171/2500000000000 : ℚ)⟩, ⟨(5873105976843/10000000000000 : ℚ),(1468276494211/2500000000000 : ℚ)⟩, ⟨(82154961977/100000000000 : ℚ),(8215496197701/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩, ⟨(1419752101277/2000000000000 : ℚ),(3549380253193/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (1/16 : ℚ)
private def cell001RightLower : Fin 4 → ℚ := Function.update cell00RightLower 1 (1/16 : ℚ)

private def cell0010Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-235145379430993/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (428117831723817/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-327663309019501/1547600000000000 : ℚ), (-4190362833655603/3301250000000000 : ℚ), (-4841253307241181/3265000000000000 : ℚ)]
          pairSlope := ![(47075288502801/60453125000000 : ℚ), (927185099192047/412656250000000 : ℚ), (31617233248377/12753906250000 : ℚ)]
          pairLower := ![(11/32 : ℚ), (211/239 : ℚ), (11115/12032 : ℚ)]
          pairUpper := ![(8863/14528 : ℚ), (343/376 : ℚ), (1471/1504 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3458020285749/5000000000000 : ℚ),(6916040571499/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1585621598977/2000000000000 : ℚ),(3964053997443/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7143125767847/10000000000000 : ℚ),(892890720981/1250000000000 : ℚ)⟩, ⟨(1614631548211/2000000000000 : ℚ),(15767886213/19531250000 : ℚ)⟩]
          upperPowers := ![⟨(164585774799/625000000000 : ℚ),(526674479357/2000000000000 : ℚ)⟩, ⟨(7803455225119/10000000000000 : ℚ),(48771595157/62500000000 : ℚ)⟩, ⟨(9418571921837/10000000000000 : ℚ),(4709285960919/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-96165648961883/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (173231408664017/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-508028664555797/2418125000000000 : ℚ), (-903233974078777/695000000000000 : ℚ), (-9942269089563303/6530000000000000 : ℚ)]
          pairSlope := ![(462767196730583/604531250000000 : ℚ), (395482086725299/173750000000000 : ℚ), (6424469397797/2550781250000 : ℚ)]
          pairLower := ![(11/32 : ℚ), (211/239 : ℚ), (11115/12032 : ℚ)]
          pairUpper := ![(8863/14528 : ℚ), (343/376 : ℚ), (1471/1504 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6868974925847/10000000000000 : ℚ),(858621865731/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7874154939273/10000000000000 : ℚ),(3937077469637/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1419752101277/2000000000000 : ℚ),(3549380253193/5000000000000 : ℚ)⟩, ⟨(4020610705999/5000000000000 : ℚ),(8041221411999/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1284550046487/5000000000000 : ℚ),(102764003719/400000000000 : ℚ)⟩, ⟨(3883848322621/5000000000000 : ℚ),(7767696645243/10000000000000 : ℚ)⟩, ⟨(2352032448627/2500000000000 : ℚ),(9408129794509/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-258114338800877/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (453991796938359/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3473955828237989/8427500000000000 : ℚ), (-540956964535121/396250000000000 : ℚ), (-8089658115617321/5285000000000000 : ℚ)]
          pairSlope := ![(150462780581359/131679687500000 : ℚ), (7456479158481691/3170000000000000 : ℚ), (52200289450189/20644531250000 : ℚ)]
          pairLower := ![(31/64 : ℚ), (217/239 : ℚ), (22623/24064 : ℚ)]
          pairUpper := ![(1301/1816 : ℚ), (44/47 : ℚ), (185/188 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(948949775003/1250000000000 : ℚ),(303663928001/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4203627749429/5000000000000 : ℚ),(8407255498859/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(963112372133/1250000000000 : ℚ),(1540979795413/2000000000000 : ℚ)⟩, ⟨(4232163342293/5000000000000 : ℚ),(8464326684587/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4063833643427/10000000000000 : ℚ),(1015958410857/2500000000000 : ℚ)⟩, ⟨(8368700201891/10000000000000 : ℚ),(2092175050473/2500000000000 : ℚ)⟩, ⟨(9574971140973/10000000000000 : ℚ),(4787485570487/5000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-105741434608849/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (184018241061413/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2789244382970151/6742000000000000 : ℚ), (-4436905422370419/3170000000000000 : ℚ), (-16623049780045511/10570000000000000 : ℚ)]
          pairSlope := ![(598009410614337/526718750000000 : ℚ), (3781923831012187/1585000000000000 : ℚ), (663310755976/258056640625 : ℚ)]
          pairLower := ![(31/64 : ℚ), (217/239 : ℚ), (22623/24064 : ℚ)]
          pairUpper := ![(1301/1816 : ℚ), (44/47 : ℚ), (185/188 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1888239903729/2500000000000 : ℚ),(7552959614917/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8364465502791/10000000000000 : ℚ),(1045558187849/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(3833893501529/5000000000000 : ℚ),(7667787003059/10000000000000 : ℚ)⟩, ⟨(1054779179667/1250000000000 : ℚ),(8438233437337/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1998315230191/5000000000000 : ℚ),(3996630460383/10000000000000 : ℚ)⟩, ⟨(1042643317317/1250000000000 : ℚ),(8341146538537/10000000000000 : ℚ)⟩, ⟨(1195909127747/1250000000000 : ℚ),(9567273021977/10000000000000 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-14708689346283/200000000000000 : ℚ), (-266755772212221/200000000000000 : ℚ), (-17/10 : ℚ), (-264089151036739/200000000000000 : ℚ)]
        slope := ![(74754750559617/200000000000000 : ℚ), (463503242214819/200000000000000 : ℚ), (27/10 : ℚ), (460580487693237/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-10573556479213039/24365000000000000 : ℚ), (-1968822331868349/1497500000000000 : ℚ), (-14447450915083/8955078125000 : ℚ)]
        pairSlope := ![(463724434758507/380703125000000 : ℚ), (3441719404404063/1497500000000000 : ℚ), (23402529040083/8955078125000 : ℚ)]
        pairLower := ![(29/64 : ℚ), (211/239 : ℚ), (23147/24064 : ℚ)]
        pairUpper := ![(179/227 : ℚ), (44/47 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7767327971667/10000000000000 : ℚ),(1941831992917/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(2145848343587/2500000000000 : ℚ),(8583393374349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1705853658123/2000000000000 : ℚ),(1066158536327/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(7143125767847/10000000000000 : ℚ),(892890720981/1250000000000 : ℚ)⟩, ⟨(9004147700421/10000000000000 : ℚ),(4502073850211/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5265424249617/10000000000000 : ℚ),(2632712124809/5000000000000 : ℚ)⟩, ⟨(8368700201891/10000000000000 : ℚ),(2092175050473/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-5714333660711/80000000000000 : ℚ), (-21869645061563/16000000000000 : ℚ), (-7/4 : ℚ), (-108234987790563/80000000000000 : ℚ)]
        slope := ![(5746986995893/16000000000000 : ℚ), (187988157794107/80000000000000 : ℚ), (11/4 : ℚ), (186767992054281/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-10631148498626921/24365000000000000 : ℚ), (-8068584737516253/5990000000000000 : ℚ), (-2971619737959/1791015625000 : ℚ)]
        pairSlope := ![(115465980034319/95175781250000 : ℚ), (13955722299152183/5990000000000000 : ℚ), (4762635362959/1791015625000 : ℚ)]
        pairLower := ![(29/64 : ℚ), (211/239 : ℚ), (23147/24064 : ℚ)]
        pairUpper := ![(179/227 : ℚ), (44/47 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7731070556467/10000000000000 : ℚ),(1932767639117/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(1068114532921/1250000000000 : ℚ),(8544916263369/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1697890836857/2000000000000 : ℚ),(4244727092143/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1419752101277/2000000000000 : ℚ),(3549380253193/5000000000000 : ℚ)⟩, ⟨(8986673327029/10000000000000 : ℚ),(898667332703/1000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5203250419517/10000000000000 : ℚ),(2601625209759/5000000000000 : ℚ)⟩, ⟨(1042643317317/1250000000000 : ℚ),(8341146538537/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell0010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell001LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0010Data) reserveBounds (by decide +kernel)

private def cell0011Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-226448264916819/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (83615709681531/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1269307366063265353/4980890000000000000 : ℚ), (-6338564635650691/5072000000000000 : ℚ), (-7606784962005773/5345000000000000 : ℚ)]
          pairSlope := ![(67394598336172887/77826406250000000 : ℚ), (11285303990043853/5072000000000000 : ℚ), (3153654815187/1304931640625 : ℚ)]
          pairLower := ![(1371/3632 : ℚ), (299/341 : ℚ), (5435/6016 : ℚ)]
          pairUpper := ![(5359/8384 : ℚ), (217/239 : ℚ), (46687/48128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6660243085787/10000000000000 : ℚ),(1665060771447/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3871097670441/5000000000000 : ℚ),(7742195340883/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(360227915229/5000000000000 : ℚ),(720455830459/10000000000000 : ℚ)⟩, ⟨(7012540543829/10000000000000 : ℚ),(701254054383/1000000000000 : ℚ)⟩, ⟨(304065843589/400000000000 : ℚ),(3800823044863/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2986810820409/10000000000000 : ℚ),(298681082041/1000000000000 : ℚ)⟩, ⟨(963112372133/1250000000000 : ℚ),(1540979795413/2000000000000 : ℚ)⟩, ⟨(9212023016629/10000000000000 : ℚ),(921202301663/1000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-92544244388467/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (169051139800939/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1263494252655686889/4980890000000000000 : ℚ), (-32439811115041013/25360000000000000 : ℚ), (-23415022136242333/16035000000000000 : ℚ)]
          pairSlope := ![(66447746739388453/77826406250000000 : ℚ), (57145581705976379/25360000000000000 : ℚ), (76839854028421/31318359375000 : ℚ)]
          pairLower := ![(1371/3632 : ℚ), (299/341 : ℚ), (5435/6016 : ℚ)]
          pairUpper := ![(5359/8384 : ℚ), (217/239 : ℚ), (46687/48128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6610303170603/10000000000000 : ℚ),(1652575792651/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(480258919889/625000000000 : ℚ),(307365708729/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(343100969641/5000000000000 : ℚ),(686201939283/10000000000000 : ℚ)⟩, ⟨(6966605617937/10000000000000 : ℚ),(3483302808969/5000000000000 : ℚ)⟩, ⟨(7563141614081/10000000000000 : ℚ),(3781570807041/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2920716071151/10000000000000 : ℚ),(182544754447/625000000000 : ℚ)⟩, ⟨(3833893501529/5000000000000 : ℚ),(7667787003059/10000000000000 : ℚ)⟩, ⟨(2299508031331/2500000000000 : ℚ),(367921285013/400000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-251082971957301/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (446165186289183/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-49628233995593917/107871500000000000 : ℚ), (-1491237296073097/1105000000000000 : ℚ), (-120746756102059/81375000000000 : ℚ)]
          pairSlope := ![(20559663560103703/16854921875000000 : ℚ), (5160882724779007/2210000000000000 : ℚ), (6306882793153/2542968750000 : ℚ)]
          pairLower := ![(3711/7264 : ℚ), (28/31 : ℚ), (11119/12032 : ℚ)]
          pairUpper := ![(773/1048 : ℚ), (223/239 : ℚ), (5885/6016 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(369239664643/500000000000 : ℚ),(7384793292861/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4131159132307/5000000000000 : ℚ),(1652463652923/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1630988207031/10000000000000 : ℚ),(203873525879/1250000000000 : ℚ)⟩, ⟨(7597139678481/10000000000000 : ℚ),(3798569839241/5000000000000 : ℚ)⟩, ⟨(8081004504589/10000000000000 : ℚ),(808100450459/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4396521187507/10000000000000 : ℚ),(1099130296877/2500000000000 : ℚ)⟩, ⟨(32397301109/39062500000 : ℚ),(1658741816781/2000000000000 : ℚ)⟩, ⟨(9422894460579/10000000000000 : ℚ),(471144723029/500000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-102808305325261/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (180753377857943/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-199617922192673247/431486000000000000 : ℚ), (-3057114869626563/2210000000000000 : ℚ), (-3306340671404781/2170000000000000 : ℚ)]
          pairSlope := ![(40932903359278037/33709843750000000 : ℚ), (209363369219011/88400000000000 : ℚ), (21359080689147/8476562500000 : ℚ)]
          pairLower := ![(3711/7264 : ℚ), (28/31 : ℚ), (11119/12032 : ℚ)]
          pairUpper := ![(773/1048 : ℚ), (223/239 : ℚ), (5885/6016 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3671725190187/5000000000000 : ℚ),(58747603043/80000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4108031314953/5000000000000 : ℚ),(8216062629907/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(197140834141/1250000000000 : ℚ),(1577126673129/10000000000000 : ℚ)⟩, ⟨(1889643756199/2500000000000 : ℚ),(7558575024797/10000000000000 : ℚ)⟩, ⟨(8049181942013/10000000000000 : ℚ),(4024590971007/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(433012148493/1000000000000 : ℚ),(4330121484931/10000000000000 : ℚ)⟩, ⟨(8265024509271/10000000000000 : ℚ),(1033128063659/1250000000000 : ℚ)⟩, ⟨(2353131879479/2500000000000 : ℚ),(9412527517917/10000000000000 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-14708689346283/200000000000000 : ℚ), (-266755772212221/200000000000000 : ℚ), (-17/10 : ℚ), (-261321122959263/200000000000000 : ℚ)]
        slope := ![(74754750559617/200000000000000 : ℚ), (463503242214819/200000000000000 : ℚ), (27/10 : ℚ), (457535000158659/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-777592341108916091/1489595000000000000 : ℚ), (-11884424854094103/9164000000000000 : ℚ), (-18047681168739/11347656250000 : ℚ)]
        pairSlope := ![(62749832875343943/46549843750000000 : ℚ), (4176558193902897/1832800000000000 : ℚ), (29395337418739/11347656250000 : ℚ)]
        pairLower := ![(3659/7264 : ℚ), (299/341 : ℚ), (11451/12032 : ℚ)]
        pairUpper := ![(107/131 : ℚ), (223/239 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7685915381153/10000000000000 : ℚ),(3842957690577/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(2145848343587/2500000000000 : ℚ),(8583393374349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2118217593327/2500000000000 : ℚ),(8472870373309/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1570014812119/10000000000000 : ℚ),(39250370303/250000000000 : ℚ)⟩, ⟨(7012540543829/10000000000000 : ℚ),(701254054383/1000000000000 : ℚ)⟩, ⟨(349965383117/400000000000 : ℚ),(4374567288963/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5790335145397/10000000000000 : ℚ),(2895167572699/5000000000000 : ℚ)⟩, ⟨(32397301109/39062500000 : ℚ),(1658741816781/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-5714333660711/80000000000000 : ℚ), (-21869645061563/16000000000000 : ℚ), (-7/4 : ℚ), (-107079636012409/80000000000000 : ℚ)]
        slope := ![(5746986995893/16000000000000 : ℚ), (187988157794107/80000000000000 : ℚ), (11/4 : ℚ), (185496831099019/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1568373844391802647/2979190000000000000 : ℚ), (-30432662726113529/22910000000000000 : ℚ), (-37111697376151/22695312500000 : ℚ)]
        pairSlope := ![(125339832584280449/93099687500000000 : ℚ), (52909920612414833/22910000000000000 : ℚ), (59807009876151/22695312500000 : ℚ)]
        pairLower := ![(3659/7264 : ℚ), (299/341 : ℚ), (11451/12032 : ℚ)]
        pairUpper := ![(107/131 : ℚ), (223/239 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(478034089341/625000000000 : ℚ),(7648545429457/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(1068114532921/1250000000000 : ℚ),(8544916263369/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131744908451/156250000000 : ℚ),(1686334828173/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1517096052893/10000000000000 : ℚ),(758548026447/5000000000000 : ℚ)⟩, ⟨(6966605617937/10000000000000 : ℚ),(3483302808969/5000000000000 : ℚ)⟩, ⟨(4363755214083/5000000000000 : ℚ),(8727510428167/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(573204149407/1000000000000 : ℚ),(5732041494071/10000000000000 : ℚ)⟩, ⟨(8265024509271/10000000000000 : ℚ),(1033128063659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell0011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell001RightLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0011Data) reserveBounds (by decide +kernel)

private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  covered_rational_split 1 cell0010Proof cell0011Proof

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 2 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (1/8 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (1/8 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-177026881457149/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (71608029537537/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-111646066690837863/1550050000000000000 : ℚ), (-13452470138393343/12680000000000000 : ℚ), (-3519015459300443/2965000000000000 : ℚ)]
        pairSlope := ![(25736991182456439/48439062500000000 : ℚ), (25483045812233097/12680000000000000 : ℚ), (37636532813441/17373046875000 : ℚ)]
        pairLower := ![(153/1048 : ℚ), (41/51 : ℚ), (1209/1504 : ℚ)]
        pairUpper := ![(1571/2656 : ℚ), (299/341 : ℚ), (11451/12032 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(162708530751/312500000000 : ℚ),(5206672984033/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6630373105327/10000000000000 : ℚ),(414398319083/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3463948427/625000000000 : ℚ),(55423174833/10000000000000 : ℚ)⟩, ⟨(2773619883431/5000000000000 : ℚ),(5547239766863/10000000000000 : ℚ)⟩, ⟨(5546025402313/10000000000000 : ℚ),(2773012701157/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(96899134967/400000000000 : ℚ),(75702449193/312500000000 : ℚ)⟩, ⟨(7012540543829/10000000000000 : ℚ),(701254054383/1000000000000 : ℚ)⟩, ⟨(349965383117/400000000000 : ℚ),(4374567288963/5000000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-72017734287643/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (144115855883637/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-13687946178019817/193756250000000000 : ℚ), (-2745667475001171/2536000000000000 : ℚ), (-7198156086540917/5930000000000000 : ℚ)]
        pairSlope := ![(25109708797514833/48439062500000000 : ℚ), (25731236504367801/12680000000000000 : ℚ), (38089977679517/17373046875000 : ℚ)]
        pairLower := ![(153/1048 : ℚ), (41/51 : ℚ), (1209/1504 : ℚ)]
        pairUpper := ![(1571/2656 : ℚ), (299/341 : ℚ), (11451/12032 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5144123877687/10000000000000 : ℚ),(643015484711/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6550720721983/10000000000000 : ℚ),(102355011281/156250000000 : ℚ)⟩]
        lowerPowers := ![⟨(10067877047/2000000000000 : ℚ),(12584846309/2500000000000 : ℚ)⟩, ⟨(2743516813213/5000000000000 : ℚ),(5487033626427/10000000000000 : ℚ)⟩, ⟨(2742905100061/5000000000000 : ℚ),(5485810200123/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(589925708939/2500000000000 : ℚ),(2359702835757/10000000000000 : ℚ)⟩, ⟨(6966605617937/10000000000000 : ℚ),(3483302808969/5000000000000 : ℚ)⟩, ⟨(4363755214083/5000000000000 : ℚ),(8727510428167/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-218009249699743/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (408199740982479/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-39878275722116903/140218000000000000 : ℚ), (-13452470138393343/12680000000000000 : ℚ), (-13644806182601/9218750000000 : ℚ)]
        pairSlope := ![(8673831672785033/8763625000000000 : ℚ), (25483045812233097/12680000000000000 : ℚ), (22863556182601/9218750000000 : ℚ)]
        pairLower := ![(721/2096 : ℚ), (41/51 : ℚ), (2713/3008 : ℚ)]
        pairUpper := ![(62/83 : ℚ), (299/341 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6412036755873/10000000000000 : ℚ),(3206018377937/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3779627231319/5000000000000 : ℚ),(7559254462639/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(560620227499/10000000000000 : ℚ),(224248091/4000000000 : ℚ)⟩, ⟨(2773619883431/5000000000000 : ℚ),(5547239766863/10000000000000 : ℚ)⟩, ⟨(1891926697271/2500000000000 : ℚ),(1513541357817/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(7012540543829/10000000000000 : ℚ),(701254054383/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-89032771102629/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (164940572527379/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-49808702541260431/175272500000000000 : ℚ), (-2745667475001171/2536000000000000 : ℚ), (-14010996922299/9218750000000 : ℚ)]
        pairSlope := ![(21484828224083619/21909062500000000 : ℚ), (25731236504367801/12680000000000000 : ℚ), (23229746922299/9218750000000 : ℚ)]
        pairLower := ![(721/2096 : ℚ), (41/51 : ℚ), (2713/3008 : ℚ)]
        pairUpper := ![(62/83 : ℚ), (299/341 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3179741825093/5000000000000 : ℚ),(6359483650187/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1874324687811/2500000000000 : ℚ),(1499459750249/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(21259642341/400000000000 : ℚ),(265745529263/5000000000000 : ℚ)⟩, ⟨(2743516813213/5000000000000 : ℚ),(5487033626427/10000000000000 : ℚ)⟩, ⟨(3764375163707/5000000000000 : ℚ),(1505750065483/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(6966605617937/10000000000000 : ℚ),(3483302808969/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 3 (3/4 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 1 (3/16 : ℚ)
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-217956510116399/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (81627512528763/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1891597120941509/6521000000000000 : ℚ), (-4071651547654429/3315000000000000 : ℚ), (-2594732991456587/1901000000000000 : ℚ)]
          pairSlope := ![(951481857090423/1018906250000000 : ℚ), (7296185852971699/3315000000000000 : ℚ), (87443026601759/37128906250000 : ℚ)]
          pairLower := ![(843/2096 : ℚ), (563/647 : ℚ), (10625/12032 : ℚ)]
          pairUpper := ![(127/192 : ℚ), (28/31 : ℚ), (23151/24064 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6410485591657/10000000000000 : ℚ),(3205242795829/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3779051505961/5000000000000 : ℚ),(7558103011923/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(171004679813/2000000000000 : ℚ),(427511699533/5000000000000 : ℚ)⟩, ⟨(6869594596667/10000000000000 : ℚ),(1717398649167/2500000000000 : ℚ)⟩, ⟨(7147859573379/10000000000000 : ℚ),(357392978669/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(409512103347/1250000000000 : ℚ),(3276096826777/10000000000000 : ℚ)⟩, ⟨(7597139678481/10000000000000 : ℚ),(3798569839241/5000000000000 : ℚ)⟩, ⟨(2252087375269/2500000000000 : ℚ),(9008349501077/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-89010833982067/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (164914709340293/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1179463642740773/4075625000000000 : ℚ), (-213655693336459/170000000000000 : ℚ), (-5320648027963859/3802000000000000 : ℚ)]
          pairSlope := ![(188021537374143/203781250000000 : ℚ), (189405277348183/85000000000000 : ℚ), (44353725937897/18564453125000 : ℚ)]
          pairLower := ![(843/2096 : ℚ), (563/647 : ℚ), (10625/12032 : ℚ)]
          pairUpper := ![(127/192 : ℚ), (28/31 : ℚ), (23151/24064 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6357916713003/10000000000000 : ℚ),(1589479178251/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7496123151831/10000000000000 : ℚ),(937015393979/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(816958159771/10000000000000 : ℚ),(204239539943/2500000000000 : ℚ)⟩, ⟨(3410996849957/5000000000000 : ℚ),(1364398739983/2000000000000 : ℚ)⟩, ⟨(443972003669/625000000000 : ℚ),(1420710411741/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1604544839263/5000000000000 : ℚ),(3209089678527/10000000000000 : ℚ)⟩, ⟨(1889643756199/2500000000000 : ℚ),(7558575024797/10000000000000 : ℚ)⟩, ⟨(4495472325903/5000000000000 : ℚ),(8990944651807/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-244173439662853/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (438394704400413/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-76951152755698047/154585000000000000 : ℚ), (-30990472739575231/23260000000000000 : ℚ), (-1710976692399969/1190000000000000 : ℚ)]
          pairSlope := ![(6177913080017283/4830781250000000 : ℚ), (10776557806576881/4652000000000000 : ℚ), (18371686758617/7553710937500 : ℚ)]
          pairLower := ![(2223/4192 : ℚ), (581/647 : ℚ), (21853/24064 : ℚ)]
          pairUpper := ![(199/264 : ℚ), (317/341 : ℚ), (2925/3008 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1795392938697/2500000000000 : ℚ),(7181571754789/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8118420451859/10000000000000 : ℚ),(405921022593/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1803844553951/10000000000000 : ℚ),(56370142311/312500000000 : ℚ)⟩, ⟨(7478835823783/10000000000000 : ℚ),(934854477973/1250000000000 : ℚ)⟩, ⟨(1927199947351/2500000000000 : ℚ),(1541759957881/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4662004664993/10000000000000 : ℚ),(2331002332497/5000000000000 : ℚ)⟩, ⟨(2052878249707/2500000000000 : ℚ),(8211512998829/10000000000000 : ℚ)⟩, ⟨(1159043449831/1250000000000 : ℚ),(9272347598649/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-3997099224021/3200000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (177513594695811/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-30995035498484603/61834000000000000 : ℚ), (-3175853692013517/2326000000000000 : ℚ), (-1755891201491339/1190000000000000 : ℚ)]
          pairSlope := ![(12316452030302277/9661562500000000 : ℚ), (42682942659643/18171875000000 : ℚ), (746192346911/302148437500 : ℚ)]
          pairLower := ![(2223/4192 : ℚ), (581/647 : ℚ), (21853/24064 : ℚ)]
          pairUpper := ![(199/264 : ℚ), (317/341 : ℚ), (2925/3008 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28550708743/40000000000 : ℚ),(7137677185751/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80687997589/100000000000 : ℚ),(8068799758901/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1747531524777/10000000000000 : ℚ),(873765762389/5000000000000 : ℚ)⟩, ⟨(1859677347031/2500000000000 : ℚ),(11901935021/16000000000 : ℚ)⟩, ⟨(3835870467159/5000000000000 : ℚ),(7671740934319/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(143643236843/312500000000 : ℚ),(4596583578977/10000000000000 : ℚ)⟩, ⟨(2045400875671/2500000000000 : ℚ),(1636320700537/2000000000000 : ℚ)⟩, ⟨(4629692112809/5000000000000 : ℚ),(9259384225619/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-209668090120803/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (15931811711421/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-433078179997316009/1356490000000000000 : ℚ), (-1401011952687059/1163000000000000 : ℚ), (-57516090641490099/43970000000000000 : ℚ)]
          pairSlope := ![(327211525985751/331174316406250 : ℚ), (12643786244996217/5815000000000000 : ℚ), (49256403786917/21469726562500 : ℚ)]
          pairLower := ![(667/1584 : ℚ), (44/51 : ℚ), (2595/3008 : ℚ)]
          pairUpper := ![(3607/5312 : ℚ), (581/647 : ℚ), (45917/48128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6166708532963/10000000000000 : ℚ),(1541677133241/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7375838755287/10000000000000 : ℚ),(921979844411/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(96783377311/1000000000000 : ℚ),(967833773111/10000000000000 : ℚ)⟩, ⟨(6712476079261/10000000000000 : ℚ),(3356238039631/5000000000000 : ℚ)⟩, ⟨(104867462093/156250000000 : ℚ),(6711517573953/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1758198112251/5000000000000 : ℚ),(3516396224503/10000000000000 : ℚ)⟩, ⟨(7478835823783/10000000000000 : ℚ),(934854477973/1250000000000 : ℚ)⟩, ⟨(4403767378187/5000000000000 : ℚ),(70460278051/80000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-85564488448611/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (160822272706557/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-432779468001573291/1356490000000000000 : ℚ), (-3582653767184777/2907500000000000 : ℚ), (-11784902002718257/8794000000000000 : ℚ)]
          pairSlope := ![(16579415583423/16956125000000 : ℚ), (25592507150382321/11630000000000000 : ℚ), (3994453769901/1717578125000 : ℚ)]
          pairLower := ![(667/1584 : ℚ), (44/51 : ℚ), (2595/3008 : ℚ)]
          pairUpper := ![(3607/5312 : ℚ), (581/647 : ℚ), (45917/48128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6111749174899/10000000000000 : ℚ),(61117491749/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7310103304843/10000000000000 : ℚ),(1827525826211/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(46343551247/500000000000 : ℚ),(926871024941/10000000000000 : ℚ)⟩, ⟨(6663108359231/10000000000000 : ℚ),(104111068113/156250000000 : ℚ)⟩, ⟨(3331069642547/5000000000000 : ℚ),(1332427857019/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(344899217369/1000000000000 : ℚ),(3448992173691/10000000000000 : ℚ)⟩, ⟨(1859677347031/2500000000000 : ℚ),(11901935021/16000000000 : ℚ)⟩, ⟨(8786848737169/10000000000000 : ℚ),(878684873717/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-237384863676453/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (430680525574437/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6989994219920863/13232500000000000 : ℚ), (-3646325739142229/2776250000000000 : ℚ), (-1247743597602541/896000000000000 : ℚ)]
          pairSlope := ![(2192478095946303/1654062500000000 : ℚ), (3186893758988187/1388125000000000 : ℚ), (83460096196777/35000000000000 : ℚ)]
          pairLower := ![(157/288 : ℚ), (91/102 : ℚ), (5367/6016 : ℚ)]
          pairUpper := ![(509/664 : ℚ), (599/647 : ℚ), (5815/6016 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1745476938797/2500000000000 : ℚ),(6981907755189/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1595113057683/2000000000000 : ℚ),(249236415263/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(971715989109/5000000000000 : ℚ),(1943431978219/10000000000000 : ℚ)⟩, ⟨(7348374738223/10000000000000 : ℚ),(459273421139/625000000000 : ℚ)⟩, ⟨(7347577453053/10000000000000 : ℚ),(3673788726527/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4878476283367/10000000000000 : ℚ),(609809535421/1250000000000 : ℚ)⟩, ⟨(8121025284391/10000000000000 : ℚ),(1015128160549/1250000000000 : ℚ)⟩, ⟨(2280831045161/2500000000000 : ℚ),(1824664836129/2000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-19419711314407/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (174298956461157/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5636934583843313/10586000000000000 : ℚ), (-29885666867687653/22210000000000000 : ℚ), (-6398765288553061/4480000000000000 : ℚ)]
          pairSlope := ![(2187739084110849/1654062500000000 : ℚ), (12921929303552709/5552500000000000 : ℚ), (16939520661481/7000000000000 : ℚ)]
          pairLower := ![(157/288 : ℚ), (91/102 : ℚ), (5367/6016 : ℚ)]
          pairUpper := ![(509/664 : ℚ), (599/647 : ℚ), (5815/6016 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1387122236743/2000000000000 : ℚ),(1733902795929/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7922679839143/10000000000000 : ℚ),(990334979893/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1885361797183/10000000000000 : ℚ),(29458778081/156250000000 : ℚ)⟩, ⟨(913320844473/1250000000000 : ℚ),(1461313351157/2000000000000 : ℚ)⟩, ⟨(7305759326977/10000000000000 : ℚ),(3652879663489/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(96281240873/200000000000 : ℚ),(4814062043651/10000000000000 : ℚ)⟩, ⟨(4044892593989/5000000000000 : ℚ),(8089785187979/10000000000000 : ℚ)⟩, ⟨(2276958998273/2500000000000 : ℚ),(9107835993093/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.cell
    { offset := ![(-14708689346283/200000000000000 : ℚ), (-266755772212221/200000000000000 : ℚ), (-17/10 : ℚ), (-257203450076827/200000000000000 : ℚ)]
      slope := ![(74754750559617/200000000000000 : ℚ), (463503242214819/200000000000000 : ℚ), (27/10 : ℚ), (452982380103081/200000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-334114481663153673/547355000000000000 : ℚ), (-7342470130500781/5815000000000000 : ℚ), (-24924946996389/16132812500000 : ℚ)]
      pairSlope := ![(25322495754256169/17104843750000000 : ℚ), (26069751068189697/11630000000000000 : ℚ), (41057759496389/16132812500000 : ℚ)]
      pairLower := ![(2267/4192 : ℚ), (44/51 : ℚ), (5603/6016 : ℚ)]
      pairUpper := ![(71/83 : ℚ), (317/341 : ℚ), (1 : ℚ)]
      anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7564807355199/10000000000000 : ℚ),(4728004597/6250000000 : ℚ)⟩]
      anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(2145848343587/2500000000000 : ℚ),(8583393374349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8388562594501/10000000000000 : ℚ),(4194281297251/5000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(1901873663919/10000000000000 : ℚ),(23773420799/125000000000 : ℚ)⟩, ⟨(6712476079261/10000000000000 : ℚ),(3356238039631/5000000000000 : ℚ)⟩, ⟨(330114451921/400000000000 : ℚ),(4126430649013/5000000000000 : ℚ)⟩]
      upperPowers := ![⟨(52477927973/80000000000 : ℚ),(3279870498313/5000000000000 : ℚ)⟩, ⟨(2052878249707/2500000000000 : ℚ),(8211512998829/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    { offset := ![(-5714333660711/80000000000000 : ℚ), (-21869645061563/16000000000000 : ℚ), (-7/4 : ℚ), (-105361373776607/80000000000000 : ℚ)]
      slope := ![(5746986995893/16000000000000 : ℚ), (187988157794107/80000000000000 : ℚ), (11/4 : ℚ), (183597070187707/80000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-337881428833312913/547355000000000000 : ℚ), (-3758576527645499/2907500000000000 : ℚ), (-7318109966407/4609375000000 : ℚ)]
      pairSlope := ![(50716183192793117/34209687500000000 : ℚ), (26408149039791123/11630000000000000 : ℚ), (11927484966407/4609375000000 : ℚ)]
      pairLower := ![(2267/4192 : ℚ), (44/51 : ℚ), (5603/6016 : ℚ)]
      pairUpper := ![(71/83 : ℚ), (317/341 : ℚ), (1 : ℚ)]
      anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7525812412613/10000000000000 : ℚ),(3762906206307/5000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(1068114532921/1250000000000 : ℚ),(8544916263369/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1043165171521/1250000000000 : ℚ),(8345321372169/10000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(461076709983/2500000000000 : ℚ),(1844306839933/10000000000000 : ℚ)⟩, ⟨(6663108359231/10000000000000 : ℚ),(104111068113/156250000000 : ℚ)⟩, ⟨(256986439651/312500000000 : ℚ),(8223566068833/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(6508721738561/10000000000000 : ℚ),(3254360869281/5000000000000 : ℚ)⟩, ⟨(2045400875671/2500000000000 : ℚ),(1636320700537/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (3/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (3/8 : ℚ)

private def cell100LeftUpper : Fin 4 → ℚ := Function.update cell10LeftUpper 2 (1/8 : ℚ)
private def cell100RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (1/8 : ℚ)

private def cell1000Data : CertificateTree :=
  (.cell
    { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-6308542240847/8000000000000 : ℚ)]
      slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (332922453427053/200000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-83666748714661769/765650000000000000 : ℚ), (-5781930416372331/5815000000000000 : ℚ), (-2330595113733683/2234000000000000 : ℚ)]
      pairSlope := ![(7467199944306671/11963281250000000 : ℚ), (2806517034543309/1453750000000000 : ℚ), (175077068893893/87265625000000 : ℚ)]
      pairLower := ![(129/664 : ℚ), (211/271 : ℚ), (2243/3008 : ℚ)]
      pairUpper := ![(1339/2144 : ℚ), (44/51 : ℚ), (5603/6016 : ℚ)]
      anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4638634000621/10000000000000 : ℚ),(2319317000311/5000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6165230619019/10000000000000 : ℚ),(308261530951/500000000000 : ℚ)⟩]
      lowerPowers := ![⟨(2397554009/200000000000 : ℚ),(119877700451/10000000000000 : ℚ)⟩, ⟨(5087981739029/10000000000000 : ℚ),(508798173903/1000000000000 : ℚ)⟩, ⟨(2263908639503/5000000000000 : ℚ),(4527817279007/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(175339864467/625000000000 : ℚ),(2805437831473/10000000000000 : ℚ)⟩, ⟨(6712476079261/10000000000000 : ℚ),(3356238039631/5000000000000 : ℚ)⟩, ⟨(330114451921/400000000000 : ℚ),(4126430649013/5000000000000 : ℚ)⟩] }
    { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-2560944537397/3200000000000 : ℚ)]
      slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (133719285221797/80000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-41229227528729303/382825000000000000 : ℚ), (-2946759836320431/2907500000000000 : ℚ), (-743192847923261/698125000000000 : ℚ)]
      pairSlope := ![(14623914429211423/23926562500000000 : ℚ), (4528854330547707/2326000000000000 : ℚ), (176799931587713/87265625000000 : ℚ)]
      pairLower := ![(129/664 : ℚ), (211/271 : ℚ), (2243/3008 : ℚ)]
      pairUpper := ![(1339/2144 : ℚ), (44/51 : ℚ), (5603/6016 : ℚ)]
      anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91462304907/200000000000 : ℚ),(4573115245351/10000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6078149328263/10000000000000 : ℚ),(759768666033/1250000000000 : ℚ)⟩]
      lowerPowers := ![⟨(22089682857/2000000000000 : ℚ),(55224207143/5000000000000 : ℚ)⟩, ⟨(1256178080099/2500000000000 : ℚ),(5024712320397/10000000000000 : ℚ)⟩, ⟨(4461865396753/10000000000000 : ℚ),(2230932698377/5000000000000 : ℚ)⟩]
      upperPowers := ![⟨(685043969657/2500000000000 : ℚ),(2740175878629/10000000000000 : ℚ)⟩, ⟨(6663108359231/10000000000000 : ℚ),(104111068113/156250000000 : ℚ)⟩, ⟨(256986439651/312500000000 : ℚ),(8223566068833/10000000000000 : ℚ)⟩] }
  )
private theorem cell1000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell100LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1000Data) reserveBounds (by decide +kernel)

private def cell1001Data : CertificateTree :=
  (.split 1 (5/16 : ℚ)
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-201580971341513/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (388552165013043/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-101411806419128363/295010000000000000 : ℚ), (-654414646768311/555250000000000 : ℚ), (-15632234061398137/12480000000000000 : ℚ)]
          pairSlope := ![(4758379787860027/4609531250000000 : ℚ), (2977147849424073/1388125000000000 : ℚ), (108909556068353/48750000000000 : ℚ)]
          pairLower := ![(579/1328 : ℚ), (493/577 : ℚ), (10135/12032 : ℚ)]
          pairUpper := ![(16283/23488 : ℚ), (91/102 : ℚ), (11383/12032 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2964426049139/5000000000000 : ℚ),(5928852098279/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1798852615801/2500000000000 : ℚ),(1439082092641/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(53157839777/500000000000 : ℚ),(1063156795541/10000000000000 : ℚ)⟩, ⟨(6539009774231/10000000000000 : ℚ),(817376221779/1250000000000 : ℚ)⟩, ⟨(629233752501/1000000000000 : ℚ),(6292337525011/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3718764175259/10000000000000 : ℚ),(185938208763/500000000000 : ℚ)⟩, ⟨(7348374738223/10000000000000 : ℚ),(459273421139/625000000000 : ℚ)⟩, ⟨(8609562122209/10000000000000 : ℚ),(860956212221/1000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-82204275175663/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (31354797623831/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-215630452216553287/626896250000000000 : ℚ), (-2676460066499567/2221000000000000 : ℚ), (-1600248259858927/1248000000000000 : ℚ)]
          pairSlope := ![(80152949592087923/78362031250000000 : ℚ), (4818937927273191/2221000000000000 : ℚ), (55157735620483/24375000000000 : ℚ)]
          pairLower := ![(579/1328 : ℚ), (493/577 : ℚ), (10135/12032 : ℚ)]
          pairUpper := ![(16283/23488 : ℚ), (91/102 : ℚ), (11383/12032 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5871733941117/10000000000000 : ℚ),(2935866970559/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1781522592263/2500000000000 : ℚ),(7126090369053/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1019932296099/10000000000000 : ℚ),(10199322961/100000000000 : ℚ)⟩, ⟨(6487771444119/10000000000000 : ℚ),(162194286103/250000000000 : ℚ)⟩, ⟨(6238588019869/10000000000000 : ℚ),(623858801987/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1825631254121/5000000000000 : ℚ),(3651262508243/10000000000000 : ℚ)⟩, ⟨(913320844473/1250000000000 : ℚ),(1461313351157/2000000000000 : ℚ)⟩, ⟨(8585725705847/10000000000000 : ℚ),(1073215713231/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-230716363015499/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (423022826483649/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1186864646608848873/2144990000000000000 : ℚ), (-1367357209672127/1058000000000000 : ℚ), (-9153954651720541/6790000000000000 : ℚ)]
          pairSlope := ![(11422723273545773/8378867187500000 : ℚ), (12022824814764753/5290000000000000 : ℚ), (1937394957664/828857421875 : ℚ)]
          pairLower := ![(1479/2656 : ℚ), (511/577 : ℚ), (21083/24064 : ℚ)]
          pairUpper := ![(2281/2936 : ℚ), (47/51 : ℚ), (1445/1504 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6785775382807/10000000000000 : ℚ),(848221922851/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7833756045993/10000000000000 : ℚ),(3916878022997/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(102912536689/500000000000 : ℚ),(2058250733781/10000000000000 : ℚ)⟩, ⟨(1440760291607/2000000000000 : ℚ),(1800950364509/2500000000000 : ℚ)⟩, ⟨(1749300423401/2500000000000 : ℚ),(1399440338721/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1264552721431/2500000000000 : ℚ),(202328435429/400000000000 : ℚ)⟩, ⟨(8020930272713/10000000000000 : ℚ),(4010465136357/5000000000000 : ℚ)⟩, ⟨(448790891029/500000000000 : ℚ),(8975817820581/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-94321128326947/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (34221905777653/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1197394743425082849/2144990000000000000 : ℚ), (-560183568232721/423200000000000 : ℚ), (-14074899417344623/10185000000000000 : ℚ)]
          pairSlope := ![(91257971602216701/67030937500000000 : ℚ), (24367309019270319/10580000000000000 : ℚ), (3772765748819/1591406250000 : ℚ)]
          pairLower := ![(1479/2656 : ℚ), (511/577 : ℚ), (21083/24064 : ℚ)]
          pairUpper := ![(2281/2936 : ℚ), (47/51 : ℚ), (1445/1504 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6737223451923/10000000000000 : ℚ),(1684305862981/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7777705858557/10000000000000 : ℚ),(3888852929279/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(399774675787/2000000000000 : ℚ),(249859172367/1250000000000 : ℚ)⟩, ⟨(7160180807923/10000000000000 : ℚ),(1790045201981/2500000000000 : ℚ)⟩, ⟨(1737771341429/2500000000000 : ℚ),(6951085365717/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(624346104847/1250000000000 : ℚ),(4994768838777/10000000000000 : ℚ)⟩, ⟨(199706009493/250000000000 : ℚ),(7988240379721/10000000000000 : ℚ)⟩, ⟨(8957875657641/10000000000000 : ℚ),(4478937828821/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-193693111346509/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (378908613596421/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1474068574662268927/4043330000000000000 : ℚ), (-14596252288111259/12696000000000000 : ℚ), (-66956849847025611/55870000000000000 : ℚ)]
          pairSlope := ![(4221369820094367/3948564453125000 : ℚ), (134043528408002761/63480000000000000 : ℚ), (118645862095307/54560546875000 : ℚ)]
          pairLower := ![(2631/5872 : ℚ), (229/271 : ℚ), (4945/6016 : ℚ)]
          pairUpper := ![(3023/4288 : ℚ), (511/577 : ℚ), (45147/48128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(712107027009/1250000000000 : ℚ),(5696856216073/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7016826177711/10000000000000 : ℚ),(438551636107/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(286117203657/2500000000000 : ℚ),(1144468814629/10000000000000 : ℚ)⟩, ⟨(1586641193763/2500000000000 : ℚ),(6346564775053/10000000000000 : ℚ)⟩, ⟨(2945017425863/5000000000000 : ℚ),(5890034851727/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(972825865269/2500000000000 : ℚ),(3891303461077/10000000000000 : ℚ)⟩, ⟨(1440760291607/2000000000000 : ℚ),(1800950364509/2500000000000 : ℚ)⟩, ⟨(8414414896307/10000000000000 : ℚ),(2103603724077/2500000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-78929258172377/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (152770016684329/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-738243492236668863/2021665000000000000 : ℚ), (-18646621526088781/15870000000000000 : ℚ), (-3424410436760287/2793500000000000 : ℚ)]
          pairSlope := ![(66991309862631931/63177031250000000 : ℚ), (33885853280212183/15870000000000000 : ℚ), (24016771765227/10912109375000 : ℚ)]
          pairLower := ![(2631/5872 : ℚ), (229/271 : ℚ), (4945/6016 : ℚ)]
          pairUpper := ![(3023/4288 : ℚ), (511/577 : ℚ), (45147/48128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(176181379849/312500000000 : ℚ),(5637804155169/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6944091667469/10000000000000 : ℚ),(694409166747/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1099437898181/10000000000000 : ℚ),(549718949091/5000000000000 : ℚ)⟩, ⟨(6293352045327/10000000000000 : ℚ),(393334502833/625000000000 : ℚ)⟩, ⟨(5832581123379/10000000000000 : ℚ),(291629056169/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(191194006143/500000000000 : ℚ),(3823880122861/10000000000000 : ℚ)⟩, ⟨(7160180807923/10000000000000 : ℚ),(1790045201981/2500000000000 : ℚ)⟩, ⟨(2096889210771/2500000000000 : ℚ),(1677511368617/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-224167053918399/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (415421786228283/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-495089893335776883/862055000000000000 : ℚ), (-1913963409214033/1508250000000000 : ℚ), (-3721185190075793/2852500000000000 : ℚ)]
          pairSlope := ![(18783052831373953/13469609375000000 : ℚ), (6777692531092577/3016500000000000 : ℚ), (51048724395703/22285156250000 : ℚ)]
          pairLower := ![(6651/11744 : ℚ), (238/271 : ℚ), (10349/12032 : ℚ)]
          pairUpper := ![(421/536 : ℚ), (529/577 : ℚ), (5745/6016 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6593148644657/10000000000000 : ℚ),(3296574322329/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(480812252579/625000000000 : ℚ),(1538599208253/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2154226897769/10000000000000 : ℚ),(215422689777/1000000000000 : ℚ)⟩, ⟨(7042724481599/10000000000000 : ℚ),(4401702801/6250000000 : ℚ)⟩, ⟨(6657535976429/10000000000000 : ℚ),(665753597643/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5209748119677/10000000000000 : ℚ),(2604874059839/5000000000000 : ℚ)⟩, ⟨(7909619994219/10000000000000 : ℚ),(395480999711/500000000000 : ℚ)⟩, ⟨(8829822120927/10000000000000 : ℚ),(275931941279/312500000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-91594789888277/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (167945378579803/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-999631790770399017/1724110000000000000 : ℚ), (-7838549533820941/6033000000000000 : ℚ), (-3049706835975631/2282000000000000 : ℚ)]
          pairSlope := ![(3753967137966921/2693921875000000 : ℚ), (27464208369184223/12066000000000000 : ℚ), (25872670820313/11142578125000 : ℚ)]
          pairLower := ![(6651/11744 : ℚ), (238/271 : ℚ), (10349/12032 : ℚ)]
          pairUpper := ![(421/536 : ℚ), (529/577 : ℚ), (5745/6016 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3271242496009/5000000000000 : ℚ),(6542484992019/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(954235105567/1250000000000 : ℚ),(7633880844537/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(65432725591/312500000000 : ℚ),(2093847218913/10000000000000 : ℚ)⟩, ⟨(6997148354819/10000000000000 : ℚ),(349857417741/500000000000 : ℚ)⟩, ⟨(1651891653567/2500000000000 : ℚ),(6607566614269/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1286804587673/2500000000000 : ℚ),(5147218350693/10000000000000 : ℚ)⟩, ⟨(984418178583/1250000000000 : ℚ),(1575069085733/2000000000000 : ℚ)⟩, ⟨(1101187005723/1250000000000 : ℚ),(1761899209157/2000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell100RightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1001Data) reserveBounds (by decide +kernel)

private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  covered_rational_split 2 cell1000Proof cell1001Proof

private def cell101Data : CertificateTree :=
  (.split 2 (1/8 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-86205893381933/200000000000000 : ℚ), (-17/10 : ℚ), (-139783511582613/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (227599364039607/200000000000000 : ℚ), (27/10 : ℚ), (308561871392919/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-12281007754703159/88975000000000000 : ℚ), (-7241187704251247/7935000000000000 : ℚ), (-6114235134257187/6722500000000000 : ℚ)]
        pairSlope := ![(3843010984926919/5560937500000000 : ℚ), (5811559191672179/3174000000000000 : ℚ), (12157110866557/6564941406250 : ℚ)]
        pairLower := ![(121/536 : ℚ), (44/59 : ℚ), (11/16 : ℚ)]
        pairUpper := ![(1223/1888 : ℚ), (229/271 : ℚ), (10961/12032 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1027819938107/2500000000000 : ℚ),(4111279752429/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(421480303777/1000000000000 : ℚ),(4214803037771/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2857054364749/5000000000000 : ℚ),(5714108729499/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(35958830893/2000000000000 : ℚ),(89897077233/5000000000000 : ℚ)⟩, ⟨(4529203091497/10000000000000 : ℚ),(2264601545749/5000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(1548160795267/5000000000000 : ℚ),(619264318107/2000000000000 : ℚ)⟩, ⟨(1586641193763/2500000000000 : ℚ),(6346564775053/10000000000000 : ℚ)⟩, ⟨(7774694935971/10000000000000 : ℚ),(1943673733993/2500000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-1384235888113/3200000000000 : ℚ), (-7/4 : ℚ), (-56618256493999/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (90399078407319/80000000000000 : ℚ), (11/4 : ℚ), (123658110814051/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-72843669752894479/533850000000000000 : ℚ), (-4912957896857147/5290000000000000 : ℚ), (-24897584290432403/26890000000000000 : ℚ)]
        pairSlope := ![(11317134951206167/16682812500000000 : ℚ), (9753800200499841/5290000000000000 : ℚ), (12249146031087/6564941406250 : ℚ)]
        pairLower := ![(121/536 : ℚ), (44/59 : ℚ), (11/16 : ℚ)]
        pairUpper := ![(1223/1888 : ℚ), (229/271 : ℚ), (10961/12032 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4044161178141/10000000000000 : ℚ),(2022080589071/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(2054524509257/5000000000000 : ℚ),(821809803703/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(281041160941/500000000000 : ℚ),(5620823218821/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(41725024983/2500000000000 : ℚ),(166900099933/10000000000000 : ℚ)⟩, ⟨(111581407923/250000000000 : ℚ),(4463256316921/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3029823183971/10000000000000 : ℚ),(757455795993/2500000000000 : ℚ)⟩, ⟨(6293352045327/10000000000000 : ℚ),(393334502833/625000000000 : ℚ)⟩, ⟨(1934634746559/2500000000000 : ℚ),(7738538986237/10000000000000 : ℚ)⟩] }
    )
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-36446088306567/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (14585238510489/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-260919215101565759/671010000000000000 : ℚ), (-1640350885119559/1497500000000000 : ℚ), (-39650549306535437/35810000000000000 : ℚ)]
          pairSlope := ![(11681086329298159/10484531250000000 : ℚ), (6137350382023631/2995000000000000 : ℚ), (72548340533231/34970703125000 : ℚ)]
          pairLower := ![(491/1072 : ℚ), (97/118 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(2731/3776 : ℚ), (238/271 : ℚ), (22381/24064 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5359718868611/10000000000000 : ℚ),(1339929717153/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6752425236337/10000000000000 : ℚ),(3376212618169/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9488206731/78125000000 : ℚ),(1214490461569/10000000000000 : ℚ)⟩, ⟨(2945589798931/5000000000000 : ℚ),(5891179597863/10000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4169483208671/10000000000000 : ℚ),(130296350271/312500000000 : ℚ)⟩, ⟨(7042724481599/10000000000000 : ℚ),(4401702801/6250000000 : ℚ)⟩, ⟨(513879770873/625000000000 : ℚ),(8222076333969/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-74174419710437/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (146847506478717/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-87221422217424557/223670000000000000 : ℚ), (-5024851368598709/4492500000000000 : ℚ), (-20250494485015877/17905000000000000 : ℚ)]
          pairSlope := ![(773337017366059/698968750000000 : ℚ), (9300902488896773/4492500000000000 : ℚ), (29331771191217/13988281250000 : ℚ)]
          pairLower := ![(491/1072 : ℚ), (97/118 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(2731/3776 : ℚ), (238/271 : ℚ), (22381/24064 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2649086418229/5000000000000 : ℚ),(5298172836459/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6674886658123/10000000000000 : ℚ),(1668721664531/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(72999260553/625000000000 : ℚ),(1167988168849/10000000000000 : ℚ)⟩, ⟨(1166747139501/2000000000000 : ℚ),(2916867848753/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4102482289893/10000000000000 : ℚ),(2051241144947/5000000000000 : ℚ)⟩, ⟨(6997148354819/10000000000000 : ℚ),(349857417741/500000000000 : ℚ)⟩, ⟨(204808084863/250000000000 : ℚ),(8192323394521/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-8582585371337/8000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (80825371815987/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17002870100754977/28407000000000000 : ℚ), (-3345372690106243/2732500000000000 : ℚ), (-319801657938201/260000000000000 : ℚ)]
          pairSlope := ![(6355332794798869/4438593750000000 : ℚ), (6004409502908589/2732500000000000 : ℚ), (1796437968821/812500000000 : ℚ)]
          pairLower := ![(1231/2144 : ℚ), (203/236 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(377/472 : ℚ), (247/271 : ℚ), (2855/3008 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3155362268873/5000000000000 : ℚ),(6310724537747/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3741915361851/5000000000000 : ℚ),(7483830723703/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2235578036151/10000000000000 : ℚ),(279447254519/1250000000000 : ℚ)⟩, ⟨(1664626879159/2500000000000 : ℚ),(6658507516637/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5451025946497/10000000000000 : ℚ),(2725512973249/5000000000000 : ℚ)⟩, ⟨(7785108836839/10000000000000 : ℚ),(194627720921/250000000000 : ℚ)⟩, ⟨(8685330672523/10000000000000 : ℚ),(2171332668131/2500000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-87600184885623/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (163246695874713/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-57261703362576323/94690000000000000 : ℚ), (-13691842016871883/10930000000000000 : ℚ), (-1145464141240721/910000000000000 : ℚ)]
          pairSlope := ![(33103358770081/23117675781250 : ℚ), (3039369852988587/1366250000000000 : ℚ), (1591718732987/710937500000 : ℚ)]
          pairLower := ![(1231/2144 : ℚ), (203/236 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(377/472 : ℚ), (247/271 : ℚ), (2855/3008 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6257156063257/10000000000000 : ℚ),(3128578031629/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7420304357941/10000000000000 : ℚ),(3710152178971/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(33975161027/156250000000 : ℚ),(2174410305729/10000000000000 : ℚ)⟩, ⟨(3304274360087/5000000000000 : ℚ),(264341948807/400000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(84220582889/156250000000 : ℚ),(5390117304897/10000000000000 : ℚ)⟩, ⟨(968637067709/1250000000000 : ℚ),(7749096541673/10000000000000 : ℚ)⟩, ⟨(541418123323/625000000000 : ℚ),(8662689973169/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (3/8 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (1/8 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-42096942652779/40000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (79854266224791/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-130663397953879213/333330000000000000 : ℚ), (-5781930416372331/5815000000000000 : ℚ), (-42341260551779/29882812500000 : ℚ)]
        pairSlope := ![(6077432092071101/5208281250000000 : ℚ), (2806517034543309/1453750000000000 : ℚ), (72224073051779/29882812500000 : ℚ)]
        pairLower := ![(553/1328 : ℚ), (211/271 : ℚ), (5251/6016 : ℚ)]
        pairUpper := ![(53/67 : ℚ), (44/51 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6190726860701/10000000000000 : ℚ),(3095363430351/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1848478384833/2500000000000 : ℚ),(7393913539333/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(469562121673/5000000000000 : ℚ),(939124243347/10000000000000 : ℚ)⟩, ⟨(5087981739029/10000000000000 : ℚ),(508798173903/1000000000000 : ℚ)⟩, ⟨(1385327037857/2000000000000 : ℚ),(3463317594643/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(531059131191/1000000000000 : ℚ),(5310591311911/10000000000000 : ℚ)⟩, ⟨(6712476079261/10000000000000 : ℚ),(3356238039631/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-85903931931017/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (32245595971721/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-21867280105973903/55555000000000000 : ℚ), (-2946759836320431/2907500000000000 : ℚ), (-17377765898513/11953125000000 : ℚ)]
        pairSlope := ![(4031575863061113/3472187500000000 : ℚ), (4528854330547707/2326000000000000 : ℚ), (29330890898513/11953125000000 : ℚ)]
        pairLower := ![(553/1328 : ℚ), (211/271 : ℚ), (5251/6016 : ℚ)]
        pairUpper := ![(53/67 : ℚ), (44/51 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(766999392241/1250000000000 : ℚ),(6135995137929/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7328544539027/10000000000000 : ℚ),(1832136134757/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(898875213159/10000000000000 : ℚ),(22471880329/250000000000 : ℚ)⟩, ⟨(1256178080099/2500000000000 : ℚ),(5024712320397/10000000000000 : ℚ)⟩, ⟨(1719923114401/2500000000000 : ℚ),(1375938491521/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5248714302957/10000000000000 : ℚ),(2624357151479/5000000000000 : ℚ)⟩, ⟨(6663108359231/10000000000000 : ℚ),(104111068113/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-14708689346283/200000000000000 : ℚ), (-266755772212221/200000000000000 : ℚ), (-17/10 : ℚ), (-251777111639199/200000000000000 : ℚ)]
        slope := ![(74754750559617/200000000000000 : ℚ), (463503242214819/200000000000000 : ℚ), (27/10 : ℚ), (446941412549433/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-367093623650427563/514470000000000000 : ℚ), (-2568049823035349/2116000000000000 : ℚ), (-307614708379/205078125000 : ℚ)]
        pairSlope := ![(5195798611207231/3215437500000000 : ℚ), (23141405543172681/10580000000000000 : ℚ), (512692833379/205078125000 : ℚ)]
        pairLower := ![(1571/2656 : ℚ), (229/271 : ℚ), (10961/12032 : ℚ)]
        pairUpper := ![(59/67 : ℚ), (47/51 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7405209165857/10000000000000 : ℚ),(3702604582929/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(2145848343587/2500000000000 : ℚ),(8583393374349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8276692824989/10000000000000 : ℚ),(827669282499/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(96899134967/400000000000 : ℚ),(75702449193/312500000000 : ℚ)⟩, ⟨(1586641193763/2500000000000 : ℚ),(6346564775053/10000000000000 : ℚ)⟩, ⟨(7774694935971/10000000000000 : ℚ),(1943673733993/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(709411891653/1000000000000 : ℚ),(7094118916531/10000000000000 : ℚ)⟩, ⟨(8020930272713/10000000000000 : ℚ),(4010465136357/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-5714333660711/80000000000000 : ℚ), (-21869645061563/16000000000000 : ℚ), (-7/4 : ℚ), (-20619559635981/16000000000000 : ℚ)]
        slope := ![(5746986995893/16000000000000 : ℚ), (187988157794107/80000000000000 : ℚ), (11/4 : ℚ), (181077105143429/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-6767245208484167/9354000000000000 : ℚ), (-13136234393418823/10580000000000000 : ℚ), (-3069177626041/1992187500000 : ℚ)]
        pairSlope := ![(592683348987313/365390625000000 : ℚ), (23425051669645653/10580000000000000 : ℚ), (5061365126041/1992187500000 : ℚ)]
        pairLower := ![(1571/2656 : ℚ), (229/271 : ℚ), (10961/12032 : ℚ)]
        pairUpper := ![(59/67 : ℚ), (47/51 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(368206422071/500000000000 : ℚ),(7364128441421/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(1068114532921/1250000000000 : ℚ),(8544916263369/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8230777506519/10000000000000 : ℚ),(205769437663/250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(589925708939/2500000000000 : ℚ),(2359702835757/10000000000000 : ℚ)⟩, ⟨(6293352045327/10000000000000 : ℚ),(393334502833/625000000000 : ℚ)⟩, ⟨(1934634746559/2500000000000 : ℚ),(7738538986237/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(881144911551/1250000000000 : ℚ),(7049159292409/10000000000000 : ℚ)⟩, ⟨(199706009493/250000000000 : ℚ),(7988240379721/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 2 (1/8 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-203125822339111/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (390424385172897/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-107498210645421629/226690000000000000 : ℚ), (-7241187704251247/7935000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
        pairSlope := ![(18326902443316109/14168125000000000 : ℚ), (5811559191672179/3174000000000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
        pairLower := ![(497/1072 : ℚ), (44/59 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(97/118 : ℚ), (229/271 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238971555693/400000000000 : ℚ),(2987144446163/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1446016241381/2000000000000 : ℚ),(3615040603453/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1254978625609/10000000000000 : ℚ),(125497862561/1000000000000 : ℚ)⟩, ⟨(4529203091497/10000000000000 : ℚ),(2264601545749/5000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2945589798931/5000000000000 : ℚ),(5891179597863/10000000000000 : ℚ)⟩, ⟨(1586641193763/2500000000000 : ℚ),(6346564775053/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-16569194768663/16000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (157551669037213/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-54137006274160187/113345000000000000 : ℚ), (-4912957896857147/5290000000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
        pairSlope := ![(9143440114323421/7084062500000000 : ℚ), (9753800200499841/5290000000000000 : ℚ), (3732592816247/1562500000000 : ℚ)]
        pairLower := ![(497/1072 : ℚ), (44/59 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(97/118 : ℚ), (229/271 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1183513912047/2000000000000 : ℚ),(1479392390059/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7161439501691/10000000000000 : ℚ),(1790359875423/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1207659241991/10000000000000 : ℚ),(150957405249/1250000000000 : ℚ)⟩, ⟨(111581407923/250000000000 : ℚ),(4463256316921/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1166747139501/2000000000000 : ℚ),(2916867848753/5000000000000 : ℚ)⟩, ⟨(6293352045327/10000000000000 : ℚ),(393334502833/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 1 (7/16 : ℚ)
      (.cell
        { offset := ![(-14708689346283/200000000000000 : ℚ), (-266755772212221/200000000000000 : ℚ), (-17/10 : ℚ), (-49551011323271/40000000000000 : ℚ)]
          slope := ![(74754750559617/200000000000000 : ℚ), (463503242214819/200000000000000 : ℚ), (27/10 : ℚ), (442432624545279/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1934136704543697663/2488730000000000000 : ℚ), (-8302291029166077/7064000000000000 : ℚ), (-17222524904587/11655273437500 : ℚ)]
          pairSlope := ![(16464377060902147/9721601562500000 : ℚ), (15142746996029029/7064000000000000 : ℚ), (28877798342087/11655273437500 : ℚ)]
          pairLower := ![(1339/2144 : ℚ), (141/169 : ℚ), (21677/24064 : ℚ)]
          pairUpper := ![(389/437 : ℚ), (247/271 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7286913429891/10000000000000 : ℚ),(1821728357473/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(2145848343587/2500000000000 : ℚ),(8583393374349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4096598375419/5000000000000 : ℚ),(8193196750839/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175339864467/625000000000 : ℚ),(2805437831473/10000000000000 : ℚ)⟩, ⟨(766491802873/1250000000000 : ℚ),(1226386884597/2000000000000 : ℚ)⟩, ⟨(1508463006943/2000000000000 : ℚ),(1885578758679/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(913006893827/1250000000000 : ℚ),(7304055150617/10000000000000 : ℚ)⟩, ⟨(7785108836839/10000000000000 : ℚ),(194627720921/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-5714333660711/80000000000000 : ℚ), (-21869645061563/16000000000000 : ℚ), (-7/4 : ℚ), (-101420595686953/80000000000000 : ℚ)]
          slope := ![(5746986995893/16000000000000 : ℚ), (187988157794107/80000000000000 : ℚ), (11/4 : ℚ), (179196934604501/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1963774070180749183/2488730000000000000 : ℚ), (-8488637159893381/7064000000000000 : ℚ), (-35368429407337/23310546875000 : ℚ)]
          pairSlope := ![(1323852880722379/777728125000000 : ℚ), (76596443670614413/35320000000000000 : ℚ), (58678976282337/23310546875000 : ℚ)]
          pairLower := ![(1339/2144 : ℚ), (141/169 : ℚ), (21677/24064 : ℚ)]
          pairUpper := ![(389/437 : ℚ), (247/271 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(905541032919/1250000000000 : ℚ),(7244328263353/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(1068114532921/1250000000000 : ℚ),(8544916263369/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1629063041859/2000000000000 : ℚ),(509082200581/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(685043969657/2500000000000 : ℚ),(2740175878629/10000000000000 : ℚ)⟩, ⟨(1215329718297/2000000000000 : ℚ),(3038324295743/5000000000000 : ℚ)⟩, ⟨(7503022285857/10000000000000 : ℚ),(3751511142929/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(907710721091/1250000000000 : ℚ),(7261685768729/10000000000000 : ℚ)⟩, ⟨(968637067709/1250000000000 : ℚ),(7749096541673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-14708689346283/200000000000000 : ℚ), (-266755772212221/200000000000000 : ℚ), (-17/10 : ℚ), (-245096305757201/200000000000000 : ℚ)]
          slope := ![(74754750559617/200000000000000 : ℚ), (463503242214819/200000000000000 : ℚ), (27/10 : ℚ), (439437231069417/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1740804326674334607/2155210000000000000 : ℚ), (-18963763899371957/16610000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(7292758419354821/4209394531250000 : ℚ), (10929070744033/5190625000000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(8909/13984 : ℚ), (97/118 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(53/59 : ℚ), (153/169 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(720871487521/1000000000000 : ℚ),(7208714875211/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(2145848343587/2500000000000 : ℚ),(8583393374349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1627545300257/2000000000000 : ℚ),(4068863250643/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(92508872867/312500000000 : ℚ),(592056786349/2000000000000 : ℚ)⟩, ⟨(2945589798931/5000000000000 : ℚ),(5891179597863/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(467869175721/625000000000 : ℚ),(7485906811537/10000000000000 : ℚ)⟩, ⟨(3822458377331/5000000000000 : ℚ),(7644916754663/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-5714333660711/80000000000000 : ℚ), (-21869645061563/16000000000000 : ℚ), (-7/4 : ℚ), (-100312169200569/80000000000000 : ℚ)]
          slope := ![(5746986995893/16000000000000 : ℚ), (187988157794107/80000000000000 : ℚ), (11/4 : ℚ), (177948162748543/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-110541673838609597/134700625000000000 : ℚ), (-1761742395597727/1510000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(117353251484988621/67350312500000000 : ℚ), (1607376831642751/755000000000000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(8909/13984 : ℚ), (97/118 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(53/59 : ℚ), (153/169 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(447822183931/625000000000 : ℚ),(7165154942897/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(1068114532921/1250000000000 : ℚ),(8544916263369/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4044276426103/5000000000000 : ℚ),(8088552852207/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(723574500861/2500000000000 : ℚ),(578859600689/2000000000000 : ℚ)⟩, ⟨(1166747139501/2000000000000 : ℚ),(2916867848753/5000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7445872742031/10000000000000 : ℚ),(465367046377/625000000000 : ℚ)⟩, ⟨(950874082187/1250000000000 : ℚ),(7606992657497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![0,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,0,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![0,1/2,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![0,1/2,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace0Part008
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![0,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfMinSixRelativeFace0Part008.checkedPacket

#print axioms solution
