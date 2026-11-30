-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_017_region_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:37:02.247367+00:00
-- url     : https://prove2.me/submissions/133148b8-50e1-405e-9121-5a5b3f994c5e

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
namespace HlawkaHalfFarEta12CoverPart051
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 0 (15/16 : ℚ)) 3 (1/2 : ℚ)) 2 (-1/16 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (31/32 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (31/32 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/2 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 3 (3/4 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 2 (1/32 : ℚ)
    (.cell
      { offset := ![(-4516406177/200000000000000 : ℚ), (-18635456080571/40000000000000 : ℚ), (-17/10 : ℚ), (-5031087254217/200000000000000 : ℚ)]
        slope := ![(-459079398603/200000000000000 : ℚ), (47804146382943/40000000000000 : ℚ), (27/10 : ℚ), (38044047672279/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-1244854614637/2530000000000000 : ℚ), (-61439022102869/6806000000000000 : ℚ), (-351439788891273/362500000000000 : ℚ)]
        pairSlope := ![(33862213663/790625000000 : ℚ), (1495154373933/13292968750000 : ℚ), (21657100866303/11328125000000 : ℚ)]
        pairLower := ![(1/86 : ℚ), (67/696 : ℚ), (47/64 : ℚ)]
        pairUpper := ![(823/5504 : ℚ), (73/352 : ℚ), (803/896 : ℚ)]
        anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(2740508247141/10000000000000 : ℚ),(1370254123571/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73986577267/5000000000000 : ℚ),(29594630907/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(138322182821/312500000000 : ℚ),(4426309850273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352259700669/5000000000000 : ℚ),(704519401339/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(5982107/1000000000000 : ℚ),(59821071/10000000000000 : ℚ)⟩, ⟨(4500875801/2500000000000 : ℚ),(3600700641/2000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(11824364329/2000000000000 : ℚ),(29560910823/5000000000000 : ℚ)⟩, ⟨(35747571181/2500000000000 : ℚ),(5719611389/400000000000 : ℚ)⟩, ⟨(743875655831/1000000000000 : ℚ),(7438756558311/10000000000000 : ℚ)⟩] }
      { offset := ![(-1510543073/80000000000000 : ℚ), (-37458347484723/80000000000000 : ℚ), (-7/4 : ℚ), (-383226437907/16000000000000 : ℚ)]
        slope := ![(-151917472531/80000000000000 : ℚ), (3802891627469/3200000000000 : ℚ), (11/4 : ℚ), (14336070794331/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1133810683739/2530000000000000 : ℚ), (-143968229615907/17015000000000000 : ℚ), (-71622874233149/72500000000000 : ℚ)]
        pairSlope := ![(153983487749/3953125000000 : ℚ), (111163901127477/1063437500000000 : ℚ), (4367691900369/2265625000000 : ℚ)]
        pairLower := ![(1/86 : ℚ), (67/696 : ℚ), (47/64 : ℚ)]
        pairUpper := ![(823/5504 : ℚ), (73/352 : ℚ), (803/896 : ℚ)]
        anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(2675596248907/10000000000000 : ℚ),(668899062227/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27373316993/2000000000000 : ℚ),(68433292483/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(4321467758487/10000000000000 : ℚ),(540183469811/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16290989539/250000000000 : ℚ),(651639581561/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(5984657/1250000000000 : ℚ),(47877257/10000000000000 : ℚ)⟩, ⟨(16015123737/10000000000000 : ℚ),(8007561869/5000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
        upperPowers := ![⟨(53763047401/10000000000000 : ℚ),(26881523701/5000000000000 : ℚ)⟩, ⟨(66086925049/5000000000000 : ℚ),(132173850099/10000000000000 : ℚ)⟩, ⟨(1849527238261/2500000000000 : ℚ),(1479621790609/2000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-348346939337/200000000000000 : ℚ), (-108161076590741/200000000000000 : ℚ), (-17/10 : ℚ), (-11248952938639/200000000000000 : ℚ)]
        slope := ![(7081688365533/200000000000000 : ℚ), (262549380647889/200000000000000 : ℚ), (27/10 : ℚ), (63140926320873/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-20105627476993/1830000000000000 : ℚ), (-50194684622441/1655000000000000 : ℚ), (-194979496068237/190000000000000 : ℚ)]
        pairSlope := ![(299020136767/2287500000000 : ℚ), (5805064073061/25859375000000 : ℚ), (2936498078441/1484375000000 : ℚ)]
        pairLower := ![(17/172 : ℚ), (245/1392 : ℚ), (97/128 : ℚ)]
        pairUpper := ![(319/1376 : ℚ), (25/88 : ℚ), (29/32 : ℚ)]
        anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(159060406751/500000000000 : ℚ),(3181208135021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(330851557017/10000000000000 : ℚ),(165425778509/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(4862025567553/10000000000000 : ℚ),(2431012783777/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1169276413349/10000000000000 : ℚ),(23385528267/200000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1208273633/625000000000 : ℚ),(19332378129/10000000000000 : ℚ)⟩, ⟨(91816871857/10000000000000 : ℚ),(45908435929/5000000000000 : ℚ)⟩, ⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩]
        upperPowers := ![⟨(193181294853/10000000000000 : ℚ),(96590647427/5000000000000 : ℚ)⟩, ⟨(334452778777/10000000000000 : ℚ),(167226389389/5000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
      { offset := ![(-126270127561/80000000000000 : ℚ), (-8720449230351/16000000000000 : ℚ), (-7/4 : ℚ), (-4348575534797/80000000000000 : ℚ)]
        slope := ![(2539833422621/80000000000000 : ℚ), (104719765597689/80000000000000 : ℚ), (11/4 : ℚ), (24150474591573/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1182987218869/114375000000000 : ℚ), (-24010377785321/827500000000000 : ℚ), (-198883172082443/190000000000000 : ℚ)]
        pairSlope := ![(1396174723187/11437500000000 : ℚ), (219993604692213/1034375000000000 : ℚ), (592797075241/296875000000 : ℚ)]
        pairLower := ![(17/172 : ℚ), (245/1392 : ℚ), (97/128 : ℚ)]
        pairUpper := ![(319/1376 : ℚ), (25/88 : ℚ), (29/32 : ℚ)]
        anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(622889230739/2000000000000 : ℚ),(97326442303/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(155306269099/5000000000000 : ℚ),(310612538199/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(4759989345349/10000000000000 : ℚ),(95199786907/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1097748845071/10000000000000 : ℚ),(68609302817/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(17219926951/10000000000000 : ℚ),(2152490869/1250000000000 : ℚ)⟩, ⟨(21044511239/2500000000000 : ℚ),(84178044957/10000000000000 : ℚ)⟩, ⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(44891456249/2500000000000 : ℚ),(179565824997/10000000000000 : ℚ)⟩, ⟨(62811283953/2000000000000 : ℚ),(157028209883/5000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (1/4 : ℚ)
private def cell001RightLower : Fin 4 → ℚ := Function.update cell00RightLower 1 (1/4 : ℚ)

private def cell0010Data : CertificateTree :=
  (.split 2 (1/32 : ℚ)
    (.split 0 (61/64 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-7210853041653/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (9544285804329/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-33820682264747/12065000000000000 : ℚ), (-319021838655263/29592500000000000 : ℚ), (-15665029610859347/11860000000000000 : ℚ)]
            pairSlope := ![(1172666407793/18851562500000 : ℚ), (447332834301639/3699062500000000 : ℚ), (106856468187273/46328125000000 : ℚ)]
            pairLower := ![(1/20 : ℚ), (155/1396 : ℚ), (2015/2304 : ℚ)]
            pairUpper := ![(3501/21760 : ℚ), (73/352 : ℚ), (1699/1792 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53020978247/2500000000000 : ℚ),(212083912989/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(883730167067/10000000000000 : ℚ),(220932541767/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(614114013/2000000000000 : ℚ),(1535285033/5000000000000 : ℚ)⟩, ⟨(26467014523/10000000000000 : ℚ),(6616753631/2500000000000 : ℚ)⟩, ⟨(6963698416677/10000000000000 : ℚ),(3481849208339/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(36025473497/5000000000000 : ℚ),(14410189399/2000000000000 : ℚ)⟩, ⟨(35747571181/2500000000000 : ℚ),(5719611389/400000000000 : ℚ)⟩, ⟨(2164958208087/2500000000000 : ℚ),(8659832832349/10000000000000 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-2764681877031/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (724122021029/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-99668780093/38608000000000 : ℚ), (-299682014020791/29592500000000000 : ℚ), (-16051177078793361/11860000000000000 : ℚ)]
            pairSlope := ![(1072993432903/18851562500000 : ℚ), (416383138585689/3699062500000000 : ℚ), (108334818400599/46328125000000 : ℚ)]
            pairLower := ![(1/20 : ℚ), (155/1396 : ℚ), (2015/2304 : ℚ)]
            pairUpper := ![(3501/21760 : ℚ), (73/352 : ℚ), (1699/1792 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(197477276929/10000000000000 : ℚ),(19747727693/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(822865932987/10000000000000 : ℚ),(205716483247/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1321714079/5000000000000 : ℚ),(2643428159/10000000000000 : ℚ)⟩, ⟨(23712495947/10000000000000 : ℚ),(5928123987/2500000000000 : ℚ)⟩, ⟨(6917188061463/10000000000000 : ℚ),(864648507683/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(65760688917/10000000000000 : ℚ),(32880344459/5000000000000 : ℚ)⟩, ⟨(66086925049/5000000000000 : ℚ),(132173850099/10000000000000 : ℚ)⟩, ⟨(16868727253/19531250000 : ℚ),(8636788353537/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-8564555637711/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (53181211511151/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2077323124323/430000000000000 : ℚ), (-319021838655263/29592500000000000 : ℚ), (-109940008022/70556640625 : ℚ)]
            pairSlope := ![(217207938163/2687500000000 : ℚ), (447332834301639/3699062500000000 : ℚ), (180496648647/70556640625 : ℚ)]
            pairLower := ![(11/160 : ℚ), (155/1396 : ℚ), (4319/4608 : ℚ)]
            pairUpper := ![(61/340 : ℚ), (73/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10075947809/400000000000 : ℚ),(125949347613/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(492418625103/5000000000000 : ℚ),(984837250207/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7254981289/10000000000000 : ℚ),(725498129/1000000000000 : ℚ)⟩, ⟨(26467014523/10000000000000 : ℚ),(6616753631/2500000000000 : ℚ)⟩, ⟨(8395585345359/10000000000000 : ℚ),(104944816817/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(48346772031/5000000000000 : ℚ),(96693544063/10000000000000 : ℚ)⟩, ⟨(35747571181/2500000000000 : ℚ),(5719611389/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-3294177725031/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (20238588501021/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13496409634809/3010000000000000 : ℚ), (-299682014020791/29592500000000000 : ℚ), (-9039506874589/5644531250000 : ℚ)]
            pairSlope := ![(350148978121/4703125000000 : ℚ), (416383138585689/3699062500000000 : ℚ), (14684038124589/5644531250000 : ℚ)]
            pairLower := ![(11/160 : ℚ), (155/1396 : ℚ), (4319/4608 : ℚ)]
            pairUpper := ![(61/340 : ℚ), (73/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(235298408929/10000000000000 : ℚ),(23529840893/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(183987168191/2000000000000 : ℚ),(229983960239/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3172999007/5000000000000 : ℚ),(1269199603/2000000000000 : ℚ)⟩, ⟨(23712495947/10000000000000 : ℚ),(5928123987/2500000000000 : ℚ)⟩, ⟨(4184220104189/5000000000000 : ℚ),(8368440208379/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(44366996433/5000000000000 : ℚ),(88733992867/10000000000000 : ℚ)⟩, ⟨(66086925049/5000000000000 : ℚ),(132173850099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-6434216140283/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (44417329186293/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1537518428407/585750000000000 : ℚ), (-4162215501718403/467910000000000000 : ℚ), (-29048072211006229/22130000000000000 : ℚ)]
            pairSlope := ![(170972407543/2860107421875 : ℚ), (7906222442503/73110937500000 : ℚ), (99304599930939/43222656250000 : ℚ)]
            pairLower := ![(67/1376 : ℚ), (71/700 : ℚ), (2903/3328 : ℚ)]
            pairUpper := ![(1973/12544 : ℚ), (553/2816 : ℚ), (545/576 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(189241651183/10000000000000 : ℚ),(11827603199/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(822543133079/10000000000000 : ℚ),(20563578327/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2858460503/10000000000000 : ℚ),(357307563/1250000000000 : ℚ)⟩, ⟨(10365800301/5000000000000 : ℚ),(20731600603/10000000000000 : ℚ)⟩, ⟨(864374710869/1250000000000 : ℚ),(6914997686953/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(67774419703/10000000000000 : ℚ),(8471802463/1250000000000 : ℚ)⟩, ⟨(123409814141/10000000000000 : ℚ),(61704907071/5000000000000 : ℚ)⟩, ⟨(4306256107843/5000000000000 : ℚ),(8612512215687/10000000000000 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-492342880783/16000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (3362824942081/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-235714759513869/97625000000000000 : ℚ), (-3896986844151563/467910000000000000 : ℚ), (-7440172808828023/5532500000000000 : ℚ)]
            pairSlope := ![(10417341165161/190673828125000 : ℚ), (1834018593253/18277734375000 : ℚ), (10066692651561/4322265625000 : ℚ)]
            pairLower := ![(67/1376 : ℚ), (71/700 : ℚ), (2903/3328 : ℚ)]
            pairUpper := ![(1973/12544 : ℚ), (553/2816 : ℚ), (545/576 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35167348627/2000000000000 : ℚ),(5494898223/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(764278395927/10000000000000 : ℚ),(95534799491/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(491513001/2000000000000 : ℚ),(1228782503/5000000000000 : ℚ)⟩, ⟨(369803353/200000000000 : ℚ),(18490167651/10000000000000 : ℚ)⟩, ⟨(1373583991731/2000000000000 : ℚ),(53655624677/78125000000 : ℚ)⟩]
            upperPowers := ![⟨(61787462481/10000000000000 : ℚ),(30893731241/5000000000000 : ℚ)⟩, ⟨(56881930403/5000000000000 : ℚ),(113763860807/10000000000000 : ℚ)⟩, ⟨(1717744424263/2000000000000 : ℚ),(2147180530329/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-7683749344649/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (9933738919317/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-125210480239981/27570000000000000 : ℚ), (-4162215501718403/467910000000000000 : ℚ), (-516525478149/332031250000 : ℚ)]
            pairSlope := ![(154838825692999/1992363281250000 : ℚ), (7906222442503/73110937500000 : ℚ), (848556728149/332031250000 : ℚ)]
            pairLower := ![(185/2752 : ℚ), (71/700 : ℚ), (6231/6656 : ℚ)]
            pairUpper := ![(481/2744 : ℚ), (553/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112996313891/5000000000000 : ℚ),(225992627783/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(919790640677/10000000000000 : ℚ),(459895320339/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3414152463/5000000000000 : ℚ),(6828304927/10000000000000 : ℚ)⟩, ⟨(10365800301/5000000000000 : ℚ),(20731600603/10000000000000 : ℚ)⟩, ⟨(4184080069087/5000000000000 : ℚ),(334726405527/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(45407189467/5000000000000 : ℚ),(18162875787/2000000000000 : ℚ)⟩, ⟨(123409814141/10000000000000 : ℚ),(61704907071/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-2949460416263/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (3772783871989/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7738651514723/1838000000000000 : ℚ), (-3896986844151563/467910000000000000 : ℚ), (-390336501309/244140625000 : ℚ)]
            pairSlope := ![(2053590982303/28718750000000 : ℚ), (1834018593253/18277734375000 : ℚ), (634477126309/244140625000 : ℚ)]
            pairLower := ![(185/2752 : ℚ), (71/700 : ℚ), (6231/6656 : ℚ)]
            pairUpper := ![(481/2744 : ℚ), (553/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(210675744017/10000000000000 : ℚ),(105337872009/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(857450879997/10000000000000 : ℚ),(428725439999/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5966079989/10000000000000 : ℚ),(596607999/1000000000000 : ℚ)⟩, ⟨(369803353/200000000000 : ℚ),(18490167651/10000000000000 : ℚ)⟩, ⟨(8340598285037/10000000000000 : ℚ),(4170299142519/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(41621015287/5000000000000 : ℚ),(3329681223/400000000000 : ℚ)⟩, ⟨(56881930403/5000000000000 : ℚ),(113763860807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.cell
      { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-14743153753881/200000000000000 : ℚ)]
        slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (14972997772107/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-391397852092013/21085000000000000 : ℚ), (-62425538277553/1990000000000000 : ℚ), (-21798450721733/15136718750000 : ℚ)]
        pairSlope := ![(22693564426449/131781250000000 : ℚ), (2270076886077/9950000000000 : ℚ), (36935169471733/15136718750000 : ℚ)]
        pairLower := ![(365/2752 : ℚ), (253/1400 : ℚ), (5881/6656 : ℚ)]
        pairUpper := ![(22/85 : ℚ), (25/88 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43362216923/1000000000000 : ℚ),(433622169231/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(693194341301/5000000000000 : ℚ),(1386388682603/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(167070591/39062500000 : ℚ),(42770071297/10000000000000 : ℚ)⟩, ⟨(98600634769/10000000000000 : ℚ),(9860063477/1000000000000 : ℚ)⟩, ⟨(3579416558779/5000000000000 : ℚ),(7158833117559/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(260081905749/10000000000000 : ℚ),(1040327623/40000000000 : ℚ)⟩, ⟨(334452778777/10000000000000 : ℚ),(167226389389/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-5727971349713/80000000000000 : ℚ)]
        slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (28778556668147/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-32506643333189/1844937500000000 : ℚ), (-478007885829403/15920000000000000 : ℚ), (-5593176310289/3784179687500 : ℚ)]
        pairSlope := ![(149434887897171/922468750000000 : ℚ), (3442509685461/15920000000000 : ℚ), (9377355997789/3784179687500 : ℚ)]
        pairLower := ![(365/2752 : ℚ), (253/1400 : ℚ), (5881/6656 : ℚ)]
        pairUpper := ![(22/85 : ℚ), (25/88 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102285202673/2500000000000 : ℚ),(409140810693/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(327029053047/2500000000000 : ℚ),(1308116212189/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(19330460507/5000000000000 : ℚ),(7732184203/2000000000000 : ℚ)⟩, ⟨(452584149/50000000000 : ℚ),(90516829801/10000000000000 : ℚ)⟩, ⟨(7114659692987/10000000000000 : ℚ),(1778664923247/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(48617242451/2000000000000 : ℚ),(7596444133/312500000000 : ℚ)⟩, ⟨(62811283953/2000000000000 : ℚ),(157028209883/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell0010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0010Data) reserveBounds (by decide +kernel)

private def cell0011Data : CertificateTree :=
  (.split 2 (1/32 : ℚ)
    (.split 0 (61/64 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-7076471815143/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (47159528253363/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7398627091304839/2138105000000000000 : ℚ), (-87952006421951/9527500000000000 : ℚ), (-14844027691307/11437500000000 : ℚ)]
            pairSlope := ![(578379759775013/8351972656250000 : ℚ), (26304802219413/238187500000000 : ℚ), (12231689964193/5361328125000 : ℚ)]
            pairLower := ![(1229/21952 : ℚ), (143/1384 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(1863/11008 : ℚ), (23/116 : ℚ), (6765/7168 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(208131523973/10000000000000 : ℚ),(104065761987/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(218331149321/2500000000000 : ℚ),(174664919457/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4166870753/10000000000000 : ℚ),(2083435377/5000000000000 : ℚ)⟩, ⟨(4358829219/2000000000000 : ℚ),(1362134131/625000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(82596562227/10000000000000 : ℚ),(20649140557/2500000000000 : ℚ)⟩, ⟨(40530183/3200000000 : ℚ),(31664205469/2500000000000 : ℚ)⟩, ⟨(4276795415687/5000000000000 : ℚ),(68428726651/80000000000 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-2712214344109/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (17883663176269/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6835357677943679/2138105000000000000 : ℚ), (-329594987959057/38110000000000000 : ℚ), (-608201933882249/457500000000000 : ℚ)]
            pairSlope := ![(106147092509773/1670394531250000 : ℚ), (122110529249901/1190937500000000 : ℚ), (12396961581529/5361328125000 : ℚ)]
            pairLower := ![(1229/21952 : ℚ), (143/1384 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(1863/11008 : ℚ), (23/116 : ℚ), (6765/7168 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96864798003/5000000000000 : ℚ),(193729596007/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(812893780739/10000000000000 : ℚ),(40644689037/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3607562961/10000000000000 : ℚ),(1803781481/5000000000000 : ℚ)⟩, ⟨(2431979267/1250000000000 : ℚ),(19455834137/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(75576572731/10000000000000 : ℚ),(18894143183/2500000000000 : ℚ)⟩, ⟨(29203310587/2500000000000 : ℚ),(116813242349/10000000000000 : ℚ)⟩, ⟨(4264439585341/5000000000000 : ℚ),(8528879170683/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-8514433837957/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (52985039575239/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-358293662433641/61070000000000000 : ℚ), (-87952006421951/9527500000000000 : ℚ), (-1029277662547/664062500000 : ℚ)]
            pairSlope := ![(13404884273347/149096679687500 : ℚ), (26304802219413/238187500000000 : ℚ), (1693340162547/664062500000 : ℚ)]
            pairLower := ![(475/6272 : ℚ), (143/1384 : ℚ), (239/256 : ℚ)]
            pairUpper := ![(65/344 : ℚ), (23/116 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62606131161/2500000000000 : ℚ),(50084904929/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(490602218289/5000000000000 : ℚ),(981204436579/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2355138329/2500000000000 : ℚ),(9420553317/10000000000000 : ℚ)⟩, ⟨(4358829219/2000000000000 : ℚ),(1362134131/625000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(27803423613/2500000000000 : ℚ),(111213694453/10000000000000 : ℚ)⟩, ⟨(40530183/3200000000 : ℚ),(31664205469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-654908696069/16000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (806469677783/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-33360030958267/6107000000000000 : ℚ), (-329594987959057/38110000000000000 : ℚ), (-1057767839323/664062500000 : ℚ)]
            pairSlope := ![(198149545759837/2385546875000000 : ℚ), (122110529249901/1190937500000000 : ℚ), (1721830339323/664062500000 : ℚ)]
            pairLower := ![(475/6272 : ℚ), (143/1384 : ℚ), (239/256 : ℚ)]
            pairUpper := ![(65/344 : ℚ), (23/116 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182731221/7812500000 : ℚ),(233895962881/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(458221407831/5000000000000 : ℚ),(916442815663/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4140099647/5000000000000 : ℚ),(1656039859/2000000000000 : ℚ)⟩, ⟨(2431979267/1250000000000 : ℚ),(19455834137/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(20464729537/2000000000000 : ℚ),(51161823843/5000000000000 : ℚ)⟩, ⟨(29203310587/2500000000000 : ℚ),(116813242349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-6344740572519/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (8805482732133/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-75014909689357/24555000000000000 : ℚ), (-223896150882289/28300000000000000 : ℚ), (-33210951934357/25625000000000 : ℚ)]
            pairSlope := ![(12416417680099/191835937500000 : ℚ), (356889666430779/3537500000000000 : ℚ), (912646058031/400390625000 : ℚ)]
            pairLower := ![(583/11072 : ℚ), (67/696 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(7243/44288 : ℚ), (529/2792 : ℚ), (8689/9216 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(186610016837/10000000000000 : ℚ),(93305008419/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(815322475197/10000000000000 : ℚ),(407661237599/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3530975381/10000000000000 : ℚ),(1765487691/5000000000000 : ℚ)⟩, ⟨(4500875801/2500000000000 : ℚ),(3600700641/2000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(18825543961/2500000000000 : ℚ),(15060435169/2000000000000 : ℚ)⟩, ⟨(28009071067/2500000000000 : ℚ),(112036284269/10000000000000 : ℚ)⟩, ⟨(4265046774639/5000000000000 : ℚ),(8530093549279/10000000000000 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-485370369447/16000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (16662201107893/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-27666141219943/9822000000000000 : ℚ), (-836797918162317/113200000000000000 : ℚ), (-2313208022315137/1742500000000000 : ℚ)]
            pairSlope := ![(2274486707903/38367187500000 : ℚ), (1321996318541097/14150000000000000 : ℚ), (393104664882/170166015625 : ℚ)]
            pairLower := ![(583/11072 : ℚ), (67/696 : ℚ), (111/128 : ℚ)]
            pairUpper := ![(7243/44288 : ℚ), (529/2792 : ℚ), (8689/9216 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34669312103/2000000000000 : ℚ),(43336640129/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(757372777631/10000000000000 : ℚ),(23667899301/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(1523831047/5000000000000 : ℚ),(609532419/2000000000000 : ℚ)⟩, ⟨(16015123737/10000000000000 : ℚ),(8007561869/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(68784272149/10000000000000 : ℚ),(1375685443/200000000000 : ℚ)⟩, ⟨(4123782023/400000000000 : ℚ),(6443409411/625000000000 : ℚ)⟩, ⟨(1701003300591/2000000000000 : ℚ),(2126254125739/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-1530059364937/40000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (49532432755581/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-127942381841437/24490000000000000 : ℚ), (-223896150882289/28300000000000000 : ℚ), (-1029277662547/664062500000 : ℚ)]
            pairSlope := ![(16088144961513/191328125000000 : ℚ), (356889666430779/3537500000000000 : ℚ), (1693340162547/664062500000 : ℚ)]
            pairLower := ![(1591/22144 : ℚ), (67/696 : ℚ), (239/256 : ℚ)]
            pairUpper := ![(505/2768 : ℚ), (529/2792 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28126091267/1250000000000 : ℚ),(225008730137/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(917267273251/10000000000000 : ℚ),(229316818313/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1634361353/2000000000000 : ℚ),(4085903383/5000000000000 : ℚ)⟩, ⟨(4500875801/2500000000000 : ℚ),(3600700641/2000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(50583432173/5000000000000 : ℚ),(101166864347/10000000000000 : ℚ)⟩, ⟨(28009071067/2500000000000 : ℚ),(112036284269/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-2936382166757/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (18810647847431/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14861161571669/3061250000000000 : ℚ), (-836797918162317/113200000000000000 : ℚ), (-1057767839323/664062500000 : ℚ)]
            pairSlope := ![(14835293745747/191328125000000 : ℚ), (1321996318541097/14150000000000000 : ℚ), (1721830339323/664062500000 : ℚ)]
            pairLower := ![(1591/22144 : ℚ), (67/696 : ℚ), (239/256 : ℚ)]
            pairUpper := ![(505/2768 : ℚ), (529/2792 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104870791669/5000000000000 : ℚ),(209741583339/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85502944761/1000000000000 : ℚ),(855029447611/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(447732697/625000000000 : ℚ),(7163723153/10000000000000 : ℚ)⟩, ⟨(16015123737/10000000000000 : ℚ),(8007561869/5000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(92916866191/10000000000000 : ℚ),(5807304137/625000000000 : ℚ)⟩, ⟨(4123782023/400000000000 : ℚ),(6443409411/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.cell
      { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-14633417428731/200000000000000 : ℚ)]
        slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (74513651618547/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-31436337442757/1561562500000000 : ℚ), (-5053951913631/173750000000000 : ℚ), (-86582995451/60546875000 : ℚ)]
        pairSlope := ![(35430711108841/195195312500000 : ℚ), (9444677476053/43437500000000 : ℚ), (147129870451/60546875000 : ℚ)]
        pairLower := ![(3017/22144 : ℚ), (245/1392 : ℚ), (225/256 : ℚ)]
        pairUpper := ![(23/86 : ℚ), (8/29 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86078926051/2000000000000 : ℚ),(26899664391/625000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68994121869/500000000000 : ℚ),(1379882437381/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(45989844481/10000000000000 : ℚ),(22994922241/5000000000000 : ℚ)⟩, ⟨(91816871857/10000000000000 : ℚ),(45908435929/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩]
        upperPowers := ![⟨(284131470431/10000000000000 : ℚ),(8879108451/312500000000 : ℚ)⟩, ⟨(61787178859/2000000000000 : ℚ),(38616986787/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-1136910070777/16000000000000 : ℚ)]
        slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (28639537866423/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-23907746759850907/1249250000000000000 : ℚ), (-9661172742373/347500000000000 : ℚ), (-888530339567/605468750000 : ℚ)]
        pairSlope := ![(1669104982868533/9759765625000000 : ℚ), (17877768212289/86875000000000 : ℚ), (1493999089567/605468750000 : ℚ)]
        pairLower := ![(3017/22144 : ℚ), (245/1392 : ℚ), (225/256 : ℚ)]
        pairUpper := ![(23/86 : ℚ), (8/29 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40603931099/1000000000000 : ℚ),(406039310991/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(650898587873/5000000000000 : ℚ),(1301797175747/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(8325453481/2000000000000 : ℚ),(20813633703/5000000000000 : ℚ)⟩, ⟨(21044511239/2500000000000 : ℚ),(84178044957/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(33249936569/1250000000000 : ℚ),(265999492553/10000000000000 : ℚ)⟩, ⟨(289669633603/10000000000000 : ℚ),(72417408401/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell0011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell001RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0011Data) reserveBounds (by decide +kernel)

private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  covered_rational_split 1 cell0010Proof cell0011Proof

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 3 cell000Proof cell001Proof

private def cell01Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (1/32 : ℚ)
      (.cell
        { offset := ![(-4516406177/200000000000000 : ℚ), (-18635456080571/40000000000000 : ℚ), (-17/10 : ℚ), (-4670094737509/200000000000000 : ℚ)]
          slope := ![(-459079398603/200000000000000 : ℚ), (47804146382943/40000000000000 : ℚ), (27/10 : ℚ), (36301695838803/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-15195889686817/17942000000000000 : ℚ), (-4848617290987/710000000000000 : ℚ), (-2997644847869/3406250000000 : ℚ)]
          pairSlope := ![(71680623753981/1401718750000000 : ℚ), (843116850273/8875000000000 : ℚ), (5761677445783/3193359375000 : ℚ)]
          pairLower := ![(47/2784 : ℚ), (59/688 : ℚ), (39/56 : ℚ)]
          pairUpper := ![(115/704 : ℚ), (65/344 : ℚ), (225/256 : ℚ)]
          anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(2740508247141/10000000000000 : ℚ),(1370254123571/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34338931893/2500000000000 : ℚ),(137355727573/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(138322182821/312500000000 : ℚ),(4426309850273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(168063406661/2500000000000 : ℚ),(134450725329/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(81851623/5000000000000 : ℚ),(163703247/10000000000000 : ℚ)⟩, ⟨(13176851397/10000000000000 : ℚ),(6588425699/5000000000000 : ℚ)⟩, ⟨(3765015479103/10000000000000 : ℚ),(58828366861/156250000000 : ℚ)⟩]
          upperPowers := ![⟨(75065086479/10000000000000 : ℚ),(938313581/125000000000 : ℚ)⟩, ⟨(27803423613/2500000000000 : ℚ),(111213694453/10000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩] }
        { offset := ![(-1510543073/80000000000000 : ℚ), (-37458347484723/80000000000000 : ℚ), (-7/4 : ℚ), (-1776194375057/80000000000000 : ℚ)]
          slope := ![(-151917472531/80000000000000 : ℚ), (3802891627469/3200000000000 : ℚ), (11/4 : ℚ), (2732130951363/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8694920032787/11213750000000000 : ℚ), (-2261037932647/355000000000000 : ℚ), (-975794474685331/1090000000000000 : ℚ)]
          pairSlope := ![(65487717208683/1401718750000000 : ℚ), (38987950661/443750000000 : ℚ), (23201368975463/12773437500000 : ℚ)]
          pairLower := ![(47/2784 : ℚ), (59/688 : ℚ), (39/56 : ℚ)]
          pairUpper := ![(115/704 : ℚ), (65/344 : ℚ), (225/256 : ℚ)]
          anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(2675596248907/10000000000000 : ℚ),(668899062227/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31717756697/2500000000000 : ℚ),(126871026789/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(4321467758487/10000000000000 : ℚ),(540183469811/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(310469426291/5000000000000 : ℚ),(620938852583/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(133483849/10000000000000 : ℚ),(2669677/200000000000 : ℚ)⟩, ⟨(2330798997/2000000000000 : ℚ),(5826997493/5000000000000 : ℚ)⟩, ⟨(115547516833/312500000000 : ℚ),(3697520538657/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4285231273/625000000000 : ℚ),(68563700369/10000000000000 : ℚ)⟩, ⟨(20464729537/2000000000000 : ℚ),(51161823843/5000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-348346939337/200000000000000 : ℚ), (-108161076590741/200000000000000 : ℚ), (-17/10 : ℚ), (-10700972069311/200000000000000 : ℚ)]
          slope := ![(7081688365533/200000000000000 : ℚ), (262549380647889/200000000000000 : ℚ), (27/10 : ℚ), (61186413058551/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1083971009060913/86170000000000000 : ℚ), (-281382254791/10859375000000 : ℚ), (-235487655713257/250000000000000 : ℚ)]
          pairSlope := ![(191983161837027/1346406250000000 : ℚ), (4411659958073/21718750000000 : ℚ), (7339413895751/3906250000000 : ℚ)]
          pairLower := ![(577/5568 : ℚ), (229/1376 : ℚ), (81/112 : ℚ)]
          pairUpper := ![(43/176 : ℚ), (23/86 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(159060406751/500000000000 : ℚ),(3181208135021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2517875781/80000000000 : ℚ),(157367236313/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(4862025567553/10000000000000 : ℚ),(2431012783777/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(566540861653/5000000000000 : ℚ),(1133081723307/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(21967811011/10000000000000 : ℚ),(5491952753/2500000000000 : ℚ)⟩, ⟨(78937984009/10000000000000 : ℚ),(7893798401/1000000000000 : ℚ)⟩, ⟨(2084447177801/5000000000000 : ℚ),(4168894355603/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(111288587761/5000000000000 : ℚ),(222577175523/10000000000000 : ℚ)⟩, ⟨(284131470431/10000000000000 : ℚ),(8879108451/312500000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
        { offset := ![(-126270127561/80000000000000 : ℚ), (-8720449230351/16000000000000 : ℚ), (-7/4 : ℚ), (-4132915282437/80000000000000 : ℚ)]
          slope := ![(2539833422621/80000000000000 : ℚ), (104719765597689/80000000000000 : ℚ), (11/4 : ℚ), (23381268500337/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-146154118996357/12310000000000000 : ℚ), (-34355924441293/1390000000000000 : ℚ), (-59959274651401/62500000000000 : ℚ)]
          pairSlope := ![(3209701479237/24042968750000 : ℚ), (1666947672807/8687500000000 : ℚ), (7397193889197/3906250000000 : ℚ)]
          pairLower := ![(577/5568 : ℚ), (229/1376 : ℚ), (81/112 : ℚ)]
          pairUpper := ![(43/176 : ℚ), (23/86 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(622889230739/2000000000000 : ℚ),(97326442303/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(147604117229/5000000000000 : ℚ),(295208234459/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(4759989345349/10000000000000 : ℚ),(95199786907/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1062784931833/10000000000000 : ℚ),(531392465917/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4903437247/2500000000000 : ℚ),(19613748989/10000000000000 : ℚ)⟩, ⟨(72168367807/10000000000000 : ℚ),(1127630747/156250000000 : ℚ)⟩, ⟨(4101892170631/10000000000000 : ℚ),(512736521329/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(51858317821/2500000000000 : ℚ),(41486654257/2000000000000 : ℚ)⟩, ⟨(33249936569/1250000000000 : ℚ),(265999492553/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (61/64 : ℚ)
      (.split 2 (1/32 : ℚ)
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-6877874631519/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (46321822650537/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-4015320196419/898000000000000 : ℚ), (-24431852080553/3490000000000000 : ℚ), (-1364885482370833/1090000000000000 : ℚ)]
              pairSlope := ![(2844624478553/35078125000000 : ℚ), (4183928541723/43625000000000 : ℚ), (237602532923/106445312500 : ℚ)]
              pairLower := ![(685/11072 : ℚ), (7/80 : ℚ), (95/112 : ℚ)]
              pairUpper := ![(261/1408 : ℚ), (65/344 : ℚ), (481/512 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(202290430337/10000000000000 : ℚ),(101145215169/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(171562306113/2000000000000 : ℚ),(428905765283/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2728501137/5000000000000 : ℚ),(218280091/400000000000 : ℚ)⟩, ⟨(13913030691/10000000000000 : ℚ),(3478257673/2500000000000 : ℚ)⟩, ⟨(3205790055781/5000000000000 : ℚ),(6411580111563/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(105609309191/10000000000000 : ℚ),(13201163649/1250000000000 : ℚ)⟩, ⟨(27803423613/2500000000000 : ℚ),(111213694453/10000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-2634708344363/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (17556734168633/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-249702891002417/60166000000000000 : ℚ), (-2849131348817/436250000000000 : ℚ), (-1397180202497943/1090000000000000 : ℚ)]
              pairSlope := ![(21962066110633/293779296875000 : ℚ), (3870264868949/43625000000000 : ℚ), (481322219721/212890625000 : ℚ)]
              pairLower := ![(685/11072 : ℚ), (7/80 : ℚ), (95/112 : ℚ)]
              pairUpper := ![(261/1408 : ℚ), (65/344 : ℚ), (481/512 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188193453167/10000000000000 : ℚ),(11762090823/625000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(798033371301/10000000000000 : ℚ),(399016685651/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(593522753/1250000000000 : ℚ),(189927281/400000000000 : ℚ)⟩, ⟨(6158743971/5000000000000 : ℚ),(12317487943/10000000000000 : ℚ)⟩, ⟨(1589755590443/2500000000000 : ℚ),(6359022361773/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1516785333/156250000000 : ℚ),(97074261313/10000000000000 : ℚ)⟩, ⟨(20464729537/2000000000000 : ℚ),(51161823843/5000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-8439598088861/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (10538268326289/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-2275350718075811/303970000000000000 : ℚ), (-24431852080553/3490000000000000 : ℚ), (-253825960541/166015625000 : ℚ)]
              pairSlope := ![(249452364491363/2374765625000000 : ℚ), (4183928541723/43625000000000 : ℚ), (419841585541/166015625000 : ℚ)]
              pairLower := ![(1829/22144 : ℚ), (7/80 : ℚ), (207/224 : ℚ)]
              pairUpper := ![(73/352 : ℚ), (65/344 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(620558683/25000000000 : ℚ),(248223473201/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(975765585767/10000000000000 : ℚ),(121970698221/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(11906540903/10000000000000 : ℚ),(1488317613/1250000000000 : ℚ)⟩, ⟨(13913030691/10000000000000 : ℚ),(3478257673/2500000000000 : ℚ)⟩, ⟨(8080724180383/10000000000000 : ℚ),(252522630637/312500000000 : ℚ)⟩]
              upperPowers := ![⟨(35747571181/2500000000000 : ℚ),(5719611389/400000000000 : ℚ)⟩, ⟨(27803423613/2500000000000 : ℚ),(111213694453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-129809280469/3200000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (20046707114489/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-2128244907845621/303970000000000000 : ℚ), (-2849131348817/436250000000000 : ℚ), (-521576071413/332031250000 : ℚ)]
              pairSlope := ![(231524889460117/2374765625000000 : ℚ), (3870264868949/43625000000000 : ℚ), (853607321413/332031250000 : ℚ)]
              pairLower := ![(1829/22144 : ℚ), (7/80 : ℚ), (207/224 : ℚ)]
              pairUpper := ![(73/352 : ℚ), (65/344 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4636045731/200000000000 : ℚ),(231802286551/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(911213959749/10000000000000 : ℚ),(3644855839/40000000000 : ℚ)⟩]
              lowerPowers := ![⟨(10510744759/10000000000000 : ℚ),(262768619/250000000000 : ℚ)⟩, ⟨(6158743971/5000000000000 : ℚ),(12317487943/10000000000000 : ℚ)⟩, ⟨(1609779510211/2000000000000 : ℚ),(503056096941/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(66086925049/5000000000000 : ℚ),(132173850099/10000000000000 : ℚ)⟩, ⟨(20464729537/2000000000000 : ℚ),(51161823843/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-15001216286643/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (75687420147561/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4021685723579837/169835000000000000 : ℚ), (-190628973343277/7268125000000000 : ℚ), (-13492315059639/9687500000000 : ℚ)]
            pairSlope := ![(26680127352879/132683593750000 : ℚ), (148495556008307/726812500000000 : ℚ), (23179815059639/9687500000000 : ℚ)]
            pairLower := ![(3203/22144 : ℚ), (457/2720 : ℚ), (193/224 : ℚ)]
            pairUpper := ![(25/88 : ℚ), (23/86 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(441212243723/10000000000000 : ℚ),(110303060931/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1401618891621/10000000000000 : ℚ),(700809445811/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(54052070917/10000000000000 : ℚ),(27026035459/5000000000000 : ℚ)⟩, ⟨(40495587467/5000000000000 : ℚ),(16198234987/2000000000000 : ℚ)⟩, ⟨(3344298924311/5000000000000 : ℚ),(6688597848623/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(334452778777/10000000000000 : ℚ),(167226389389/5000000000000 : ℚ)⟩, ⟨(284131470431/10000000000000 : ℚ),(8879108451/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-5830106282977/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (29104055101649/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3834708651498539/169835000000000000 : ℚ), (-2909911803164603/116290000000000000 : ℚ), (-3459931695247/2421875000000 : ℚ)]
            pairSlope := ![(126066680528173/663417968750000 : ℚ), (140292639015613/726812500000000 : ℚ), (5881806695247/2421875000000 : ℚ)]
            pairLower := ![(3203/22144 : ℚ), (457/2720 : ℚ), (193/224 : ℚ)]
            pairUpper := ![(25/88 : ℚ), (23/86 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(104109040767/2500000000000 : ℚ),(416436163069/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1322911595529/10000000000000 : ℚ),(132291159553/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(49071279401/10000000000000 : ℚ),(24535639701/5000000000000 : ℚ)⟩, ⟨(74080697729/10000000000000 : ℚ),(7408069773/1000000000000 : ℚ)⟩, ⟨(1327793520543/2000000000000 : ℚ),(1659741900679/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(62811283953/2000000000000 : ℚ),(157028209883/5000000000000 : ℚ)⟩, ⟨(33249936569/1250000000000 : ℚ),(265999492553/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (1/32 : ℚ)
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-9939204587/320000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (43445197443843/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-577498758439927/155702000000000000 : ℚ), (-746474856282259/115080000000000000 : ℚ), (-5054607370617381/4010000000000000 : ℚ)]
              pairSlope := ![(27801695503439/380131835937500 : ℚ), (654557706327611/7192500000000000 : ℚ), (4387902725691/1958007812500 : ℚ)]
              pairLower := ![(105/1856 : ℚ), (59/688 : ℚ), (491/576 : ℚ)]
              pairUpper := ![(3959/22528 : ℚ), (505/2768 : ℚ), (481/512 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182705966671/10000000000000 : ℚ),(11419122917/625000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201135173351/2500000000000 : ℚ),(160908138681/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2142992187/5000000000000 : ℚ),(274303/640000000 : ℚ)⟩, ⟨(13176851397/10000000000000 : ℚ),(6588425699/5000000000000 : ℚ)⟩, ⟨(3248997130853/5000000000000 : ℚ),(6497994261707/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(18287726971/2000000000000 : ℚ),(11429829357/1250000000000 : ℚ)⟩, ⟨(50583432173/5000000000000 : ℚ),(101166864347/10000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-475029955867/16000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (16435424740647/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-667979214620001/194627500000000000 : ℚ), (-347667976050377/57540000000000000 : ℚ), (-1034961950645739/802000000000000 : ℚ)]
              pairSlope := ![(25555805252549/380131835937500 : ℚ), (302257249450717/3596250000000000 : ℚ), (8889775816059/3916015625000 : ℚ)]
              pairLower := ![(105/1856 : ℚ), (59/688 : ℚ), (491/576 : ℚ)]
              pairUpper := ![(3959/22528 : ℚ), (505/2768 : ℚ), (481/512 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33930711133/2000000000000 : ℚ),(84826777833/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(373532380469/5000000000000 : ℚ),(747064760939/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(742525111/2000000000000 : ℚ),(928156389/2500000000000 : ℚ)⟩, ⟨(2330798997/2000000000000 : ℚ),(5826997493/5000000000000 : ℚ)⟩, ⟨(161158153449/250000000000 : ℚ),(6446326137961/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(41912433863/5000000000000 : ℚ),(83824867727/10000000000000 : ℚ)⟩, ⟨(92916866191/10000000000000 : ℚ),(5807304137/625000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-7600290227743/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (49328329097277/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-369217186935249/58778000000000000 : ℚ), (-746474856282259/115080000000000000 : ℚ), (-2546008777597/1660156250000 : ℚ)]
              pairSlope := ![(108865726197921/1148007812500000 : ℚ), (654557706327611/7192500000000000 : ℚ), (4206165027597/1660156250000 : ℚ)]
              pairLower := ![(851/11136 : ℚ), (59/688 : ℚ), (1067/1152 : ℚ)]
              pairUpper := ![(553/2816 : ℚ), (505/2768 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(223537947873/10000000000000 : ℚ),(111768973937/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7307900607/80000000000 : ℚ),(228371893969/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1206565561/1250000000000 : ℚ),(9652524489/10000000000000 : ℚ)⟩, ⟨(13176851397/10000000000000 : ℚ),(6588425699/5000000000000 : ℚ)⟩, ⟨(8130593321067/10000000000000 : ℚ),(2032648330267/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(123409814141/10000000000000 : ℚ),(61704907071/5000000000000 : ℚ)⟩, ⟨(50583432173/5000000000000 : ℚ),(101166864347/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-116673363339/3200000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (18730861670103/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1721525010688897/293890000000000000 : ℚ), (-347667976050377/57540000000000000 : ℚ), (-1307992218167/830078125000 : ℚ)]
              pairSlope := ![(5037454093617/57400390625000 : ℚ), (302257249450717/3596250000000000 : ℚ), (2138070343167/830078125000 : ℚ)]
              pairLower := ![(851/11136 : ℚ), (59/688 : ℚ), (1067/1152 : ℚ)]
              pairUpper := ![(553/2816 : ℚ), (505/2768 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8333811667/400000000000 : ℚ),(52086322919/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(425701401593/5000000000000 : ℚ),(851402803187/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(4243956593/5000000000000 : ℚ),(8487913187/10000000000000 : ℚ)⟩, ⟨(2330798997/2000000000000 : ℚ),(5826997493/5000000000000 : ℚ)⟩, ⟨(1619898605659/2000000000000 : ℚ),(1012436628537/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(56881930403/5000000000000 : ℚ),(113763860807/10000000000000 : ℚ)⟩, ⟨(92916866191/10000000000000 : ℚ),(5807304137/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-13950355008441/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (14460869791431/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-591102806970483/27425000000000000 : ℚ), (-1421382029393593/56617500000000000 : ℚ), (-16965315602243/12109375000000 : ℚ)]
            pairSlope := ![(81173061542111/428515625000000 : ℚ), (701635754546507/3538593750000000 : ℚ), (29074690602243/12109375000000 : ℚ)]
            pairLower := ![(519/3712 : ℚ), (229/1376 : ℚ), (997/1152 : ℚ)]
            pairUpper := ![(193/704 : ℚ), (181/692 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41030455907/1000000000000 : ℚ),(410304559071/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(334742356283/2500000000000 : ℚ),(1338969425133/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(24659278081/5000000000000 : ℚ),(49318556163/10000000000000 : ℚ)⟩, ⟨(78937984009/10000000000000 : ℚ),(7893798401/1000000000000 : ℚ)⟩, ⟨(1692369705493/2500000000000 : ℚ),(6769478821973/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(303779564131/10000000000000 : ℚ),(75944891033/2500000000000 : ℚ)⟩, ⟨(53515020087/2000000000000 : ℚ),(66893775109/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-5414410290447/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (27765795783737/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1125265815221499/54850000000000000 : ℚ), (-2709763508481919/113235000000000000 : ℚ), (-870196346437/605468750000 : ℚ)]
            pairSlope := ![(76575336824899/428515625000000 : ℚ), (662267977809169/3538593750000000 : ℚ), (1475665096437/605468750000 : ℚ)]
            pairLower := ![(519/3712 : ℚ), (229/1376 : ℚ), (997/1152 : ℚ)]
            pairUpper := ![(193/704 : ℚ), (181/692 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(386743592173/10000000000000 : ℚ),(193371796087/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1262081626533/10000000000000 : ℚ),(631040813267/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(44698023893/10000000000000 : ℚ),(22349011947/5000000000000 : ℚ)⟩, ⟨(72168367807/10000000000000 : ℚ),(1127630747/156250000000 : ℚ)⟩, ⟨(6720744230139/10000000000000 : ℚ),(336037211507/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(142373050857/5000000000000 : ℚ),(56949220343/2000000000000 : ℚ)⟩, ⟨(250221325949/10000000000000 : ℚ),(5004426519/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (63/64 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (63/64 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (1/32 : ℚ)
      (.cell
        { offset := ![(-4516406177/200000000000000 : ℚ), (-18635456080571/40000000000000 : ℚ), (-17/10 : ℚ), (-4105517552527/200000000000000 : ℚ)]
          slope := ![(-459079398603/200000000000000 : ℚ), (47804146382943/40000000000000 : ℚ), (27/10 : ℚ), (33472969277031/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-48956164791947/111115000000000000 : ℚ), (-44662782304233/6895000000000000 : ℚ), (-334452716839253/362500000000000 : ℚ)]
          pairSlope := ![(4485702678677/108510742187500 : ℚ), (4951281267867/53867187500000 : ℚ), (21027644972607/11328125000000 : ℚ)]
          pairLower := ![(5/464 : ℚ), (39/464 : ℚ), (297/416 : ℚ)]
          pairUpper := ![(827/5632 : ℚ), (261/1408 : ℚ), (739/832 : ℚ)]
          anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(2740508247141/10000000000000 : ℚ),(1370254123571/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120750516249/10000000000000 : ℚ),(96600413/8000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(138322182821/312500000000 : ℚ),(4426309850273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(309934900713/5000000000000 : ℚ),(619869801427/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(48710261/10000000000000 : ℚ),(24355131/5000000000000 : ℚ)⟩, ⟨(12481761833/10000000000000 : ℚ),(6240880917/5000000000000 : ℚ)⟩, ⟨(805230870219/2000000000000 : ℚ),(503269293887/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(56295765793/10000000000000 : ℚ),(28147882897/5000000000000 : ℚ)⟩, ⟨(105609309191/10000000000000 : ℚ),(13201163649/1250000000000 : ℚ)⟩, ⟨(7261176654573/10000000000000 : ℚ),(3630588327287/5000000000000 : ℚ)⟩] }
        { offset := ![(-1510543073/80000000000000 : ℚ), (-37458347484723/80000000000000 : ℚ), (-7/4 : ℚ), (-1557745329193/80000000000000 : ℚ)]
          slope := ![(-151917472531/80000000000000 : ℚ), (3802891627469/3200000000000 : ℚ), (11/4 : ℚ), (12566160018511/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-89086822933839/222230000000000000 : ℚ), (-1486230298679/246250000000000 : ℚ), (-681015539362231/725000000000000 : ℚ)]
          pairSlope := ![(16303417998747/434042968750000 : ℚ), (1307081189843/15390625000000 : ℚ), (5296488658773/2832031250000 : ℚ)]
          pairLower := ![(5/464 : ℚ), (39/464 : ℚ), (297/416 : ℚ)]
          pairUpper := ![(827/5632 : ℚ), (261/1408 : ℚ), (739/832 : ℚ)]
          anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(2675596248907/10000000000000 : ℚ),(668899062227/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13908440439/1250000000000 : ℚ),(111267523513/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(4321467758487/10000000000000 : ℚ),(540183469811/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2284756367/40000000000 : ℚ),(571189091751/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19418383/5000000000000 : ℚ),(38836767/10000000000000 : ℚ)⟩, ⟨(441126567/400000000000 : ℚ),(689260261/625000000000 : ℚ)⟩, ⟨(3958891290753/10000000000000 : ℚ),(1979445645377/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(51146730179/10000000000000 : ℚ),(2557336509/500000000000 : ℚ)⟩, ⟨(1516785333/156250000000 : ℚ),(97074261313/10000000000000 : ℚ)⟩, ⟨(7218268926921/10000000000000 : ℚ),(3609134463461/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-348346939337/200000000000000 : ℚ), (-108161076590741/200000000000000 : ℚ), (-17/10 : ℚ), (-9825600171723/200000000000000 : ℚ)]
          slope := ![(7081688365533/200000000000000 : ℚ), (262549380647889/200000000000000 : ℚ), (27/10 : ℚ), (57985353840087/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-574550737708547/53630000000000000 : ℚ), (-42525525584963/1690000000000000 : ℚ), (-186606769465447/190000000000000 : ℚ)]
          pairSlope := ![(53860700637293/418984375000000 : ℚ), (15788632768271/79218750000000 : ℚ), (5720568947639/2968750000000 : ℚ)]
          pairLower := ![(91/928 : ℚ), (153/928 : ℚ), (615/832 : ℚ)]
          pairUpper := ![(323/1408 : ℚ), (93/352 : ℚ), (187/208 : ℚ)]
          anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(159060406751/500000000000 : ℚ),(3181208135021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288988240343/10000000000000 : ℚ),(36123530043/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(4862025567553/10000000000000 : ℚ),(2431012783777/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107380284889/1000000000000 : ℚ),(1073802848891/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9462420153/5000000000000 : ℚ),(18924840307/10000000000000 : ℚ)⟩, ⟨(38481973107/5000000000000 : ℚ),(15392789243/2000000000000 : ℚ)⟩, ⟨(4422112954441/10000000000000 : ℚ),(2211056477221/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(187767162053/10000000000000 : ℚ),(93883581027/5000000000000 : ℚ)⟩, ⟨(5498810653/200000000000 : ℚ),(274940532651/10000000000000 : ℚ)⟩, ⟨(3751209655431/5000000000000 : ℚ),(7502419310863/10000000000000 : ℚ)⟩] }
        { offset := ![(-126270127561/80000000000000 : ℚ), (-8720449230351/16000000000000 : ℚ), (-7/4 : ℚ), (-3788837570193/80000000000000 : ℚ)]
          slope := ![(2539833422621/80000000000000 : ℚ), (104719765597689/80000000000000 : ℚ), (11/4 : ℚ), (22123050648303/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-540626991675977/53630000000000000 : ℚ), (-129733603069/5408000000000 : ℚ), (-665682649869771/665000000000000 : ℚ)]
          pairSlope := ![(50271579348089/418984375000000 : ℚ), (19874525352209/105625000000000 : ℚ), (40388484978153/20781250000000 : ℚ)]
          pairLower := ![(91/928 : ℚ), (153/928 : ℚ), (615/832 : ℚ)]
          pairUpper := ![(323/1408 : ℚ), (93/352 : ℚ), (187/208 : ℚ)]
          anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(622889230739/2000000000000 : ℚ),(97326442303/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67657813753/2500000000000 : ℚ),(270631255013/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(4759989345349/10000000000000 : ℚ),(95199786907/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(502796605643/5000000000000 : ℚ),(1005593211287/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(263285487/156250000000 : ℚ),(16850271169/10000000000000 : ℚ)⟩, ⟨(2813225151/400000000000 : ℚ),(8791328597/1250000000000 : ℚ)⟩, ⟨(27223718063/62500000000 : ℚ),(4355794890081/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(174441428999/10000000000000 : ℚ),(174441429/10000000000 : ℚ)⟩, ⟨(64309597677/2500000000000 : ℚ),(257238390709/10000000000000 : ℚ)⟩, ⟨(7462601426861/10000000000000 : ℚ),(3731300713431/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (1/2 : ℚ)
      (.split 2 (1/32 : ℚ)
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-5687482472051/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (41097903846003/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1574590448489/615250000000000 : ℚ), (-66092027917779/9470000000000000 : ℚ), (-1662031656184021/1280000000000000 : ℚ)]
              pairSlope := ![(5728389632217/96132812500000 : ℚ), (7000553566853/73984375000000 : ℚ), (22821856708859/10000000000000 : ℚ)]
              pairLower := ![(11/232 : ℚ), (5/56 : ℚ), (111/128 : ℚ)]
              pairUpper := ![(3517/22272 : ℚ), (261/1408 : ℚ), (1571/1664 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33455779247/2000000000000 : ℚ),(41819724059/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190268073361/2500000000000 : ℚ),(152214458689/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(106414959/400000000000 : ℚ),(332546747/1250000000000 : ℚ)⟩, ⟨(7346514551/5000000000000 : ℚ),(14693029103/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(34251966483/5000000000000 : ℚ),(68503932967/10000000000000 : ℚ)⟩, ⟨(105609309191/10000000000000 : ℚ),(13201163649/1250000000000 : ℚ)⟩, ⟨(4280866994959/5000000000000 : ℚ),(8561733989919/10000000000000 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-2171050632251/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (15522059892119/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-57929350127233/24610000000000000 : ℚ), (-30817824440591/4735000000000000 : ℚ), (-851234776818391/640000000000000 : ℚ)]
              pairSlope := ![(1308930148701/24033203125000 : ℚ), (6472087041343/73984375000000 : ℚ), (2313043954949/1000000000000 : ℚ)]
              pairLower := ![(11/232 : ℚ), (5/56 : ℚ), (111/128 : ℚ)]
              pairUpper := ![(3517/22272 : ℚ), (261/1408 : ℚ), (1571/1664 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(155075045159/10000000000000 : ℚ),(3876876129/250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352774088457/5000000000000 : ℚ),(141109635383/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1142109989/5000000000000 : ℚ),(2284219979/10000000000000 : ℚ)⟩, ⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(6246491647/1000000000000 : ℚ),(62464916471/10000000000000 : ℚ)⟩, ⟨(1516785333/156250000000 : ℚ),(97074261313/10000000000000 : ℚ)⟩, ⟨(1707429847953/2000000000000 : ℚ),(4268574619883/5000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-1370582047683/40000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (1848635599833/8000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-6826618917187/1535000000000000 : ℚ), (-66092027917779/9470000000000000 : ℚ), (-1029277662547/664062500000 : ℚ)]
              pairSlope := ![(3714457675557/47968750000000 : ℚ), (7000553566853/73984375000000 : ℚ), (1693340162547/664062500000 : ℚ)]
              pairLower := ![(61/928 : ℚ), (5/56 : ℚ), (239/256 : ℚ)]
              pairUpper := ![(245/1392 : ℚ), (261/1408 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201556183481/10000000000000 : ℚ),(100778091741/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(855849814737/10000000000000 : ℚ),(427924907369/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1285408047/2000000000000 : ℚ),(1606760059/2500000000000 : ℚ)⟩, ⟨(7346514551/5000000000000 : ℚ),(14693029103/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(91816871857/10000000000000 : ℚ),(45908435929/5000000000000 : ℚ)⟩, ⟨(105609309191/10000000000000 : ℚ),(13201163649/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-524993692809/16000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (17515404448883/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-12656079376541/3070000000000000 : ℚ), (-30817824440591/4735000000000000 : ℚ), (-1057767839323/664062500000 : ℚ)]
              pairSlope := ![(3417745212771/47968750000000 : ℚ), (6472087041343/73984375000000 : ℚ), (1721830339323/664062500000 : ℚ)]
              pairLower := ![(61/928 : ℚ), (5/56 : ℚ), (239/256 : ℚ)]
              pairUpper := ![(245/1392 : ℚ), (261/1408 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18749774743/1000000000000 : ℚ),(187497747431/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199038686919/2500000000000 : ℚ),(796154747677/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(560918949/1000000000000 : ℚ),(5609189491/10000000000000 : ℚ)⟩, ⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(21044511239/2500000000000 : ℚ),(84178044957/10000000000000 : ℚ)⟩, ⟨(1516785333/156250000000 : ℚ),(97074261313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-13048694408943/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (69325610363361/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-31215297964297/1730000000000000 : ℚ), (-60808972955043/2330000000000000 : ℚ), (-86582995451/60546875000 : ℚ)]
            pairSlope := ![(365497955997/2162500000000 : ℚ), (7384791869301/36406250000000 : ℚ), (147129870451/60546875000 : ℚ)]
            pairLower := ![(61/464 : ℚ), (19/112 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(89/348 : ℚ), (93/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(383785129673/10000000000000 : ℚ),(191892564837/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1283807599321/10000000000000 : ℚ),(641903799661/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2088151533/500000000000 : ℚ),(41763030661/10000000000000 : ℚ)⟩, ⟨(10390969603/1250000000000 : ℚ),(3325110273/400000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(25181932721/1000000000000 : ℚ),(251819327211/10000000000000 : ℚ)⟩, ⟨(5498810653/200000000000 : ℚ),(274940532651/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-1011639049223/16000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (26589001773147/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7403123509167/432500000000000 : ℚ), (-29001501352727/1165000000000000 : ℚ), (-888530339567/605468750000 : ℚ)]
            pairSlope := ![(8590768017303/54062500000000 : ℚ), (13949838980077/72812500000000 : ℚ), (1493999089567/605468750000 : ℚ)]
            pairLower := ![(61/464 : ℚ), (19/112 : ℚ), (225/256 : ℚ)]
            pairUpper := ![(89/348 : ℚ), (93/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72259932087/2000000000000 : ℚ),(90324915109/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151073873711/1250000000000 : ℚ),(1208590989689/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(37733978681/10000000000000 : ℚ),(18866989341/5000000000000 : ℚ)⟩, ⟨(76071650707/10000000000000 : ℚ),(19017912677/2500000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(235222898619/10000000000000 : ℚ),(11761144931/500000000000 : ℚ)⟩, ⟨(64309597677/2500000000000 : ℚ),(257238390709/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (1/32 : ℚ)
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-5588247951199/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (40644943919829/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-274694366717771/90490000000000000 : ℚ), (-960567794757/160000000000000 : ℚ), (-1742351533552087/1372500000000000 : ℚ)]
              pairSlope := ![(724099321176/11046142578125 : ℚ), (862769321511/10000000000000 : ℚ), (4826383887299/2144531250000 : ℚ)]
              pairLower := ![(23/448 : ℚ), (39/464 : ℚ), (713/832 : ℚ)]
              pairUpper := ![(1871/11264 : ℚ), (245/1392 : ℚ), (481/512 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164360233857/10000000000000 : ℚ),(82180116929/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(752684146663/10000000000000 : ℚ),(94085518333/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(824431407/2500000000000 : ℚ),(3297725629/10000000000000 : ℚ)⟩, ⟨(12481761833/10000000000000 : ℚ),(6240880917/5000000000000 : ℚ)⟩, ⟨(6591871755787/10000000000000 : ℚ),(1647967938947/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(19632205983/2500000000000 : ℚ),(78528823933/10000000000000 : ℚ)⟩, ⟨(91816871857/10000000000000 : ℚ),(45908435929/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-2132475180959/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (3069196147633/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-126681995642121/45245000000000000 : ℚ), (-7146931036849/1280000000000000 : ℚ), (-3568020049623439/2745000000000000 : ℚ)]
              pairSlope := ![(5308737948283/88369140625000 : ℚ), (6364039627947/80000000000000 : ℚ), (4889657296693/2144531250000 : ℚ)]
              pairLower := ![(23/448 : ℚ), (39/464 : ℚ), (713/832 : ℚ)]
              pairUpper := ![(1871/11264 : ℚ), (245/1392 : ℚ), (481/512 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152319655781/10000000000000 : ℚ),(76159827891/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(697544579007/10000000000000 : ℚ),(10899134047/156250000000 : ℚ)⟩]
              lowerPowers := ![⟨(2842739149/10000000000000 : ℚ),(56854783/200000000000 : ℚ)⟩, ⟨(441126567/400000000000 : ℚ),(689260261/625000000000 : ℚ)⟩, ⟨(6541194453057/10000000000000 : ℚ),(3270597226529/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(17946846957/2500000000000 : ℚ),(71787387829/10000000000000 : ℚ)⟩, ⟨(21044511239/2500000000000 : ℚ),(84178044957/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-6815570748997/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (46057178314107/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-312715548539/60000000000000 : ℚ), (-960567794757/160000000000000 : ℚ), (-841437233269/546875000000 : ℚ)]
              pairSlope := ![(358968463469/4218750000000 : ℚ), (862769321511/10000000000000 : ℚ), (1388312233269/546875000000 : ℚ)]
              pairLower := ![(9/128 : ℚ), (39/464 : ℚ), (1545/1664 : ℚ)]
              pairUpper := ![(261/1408 : ℚ), (245/1392 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50114490801/2500000000000 : ℚ),(40091592641/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10661383869/125000000000 : ℚ),(852910709521/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(12481761833/10000000000000 : ℚ),(6240880917/5000000000000 : ℚ)⟩, ⟨(4092257385939/5000000000000 : ℚ),(8184514771879/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(105609309191/10000000000000 : ℚ),(13201163649/1250000000000 : ℚ)⟩, ⟨(91816871857/10000000000000 : ℚ),(45908435929/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-2610401655873/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (17453488160779/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-436025388721/90000000000000 : ℚ), (-7146931036849/1280000000000000 : ℚ), (-3674610766641/2324218750000 : ℚ)]
              pairSlope := ![(248390192171/3164062500000 : ℚ), (6364039627947/80000000000000 : ℚ), (5998829516641/2324218750000 : ℚ)]
              pairLower := ![(9/128 : ℚ), (39/464 : ℚ), (1545/1664 : ℚ)]
              pairUpper := ![(261/1408 : ℚ), (245/1392 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46614315283/2500000000000 : ℚ),(186457261133/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96843307/1220703125 : ℚ),(158668074189/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(441126567/400000000000 : ℚ),(689260261/625000000000 : ℚ)⟩, ⟨(8154206302571/10000000000000 : ℚ),(2038551575643/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(1516785333/156250000000 : ℚ),(97074261313/10000000000000 : ℚ)⟩, ⟨(21044511239/2500000000000 : ℚ),(84178044957/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-12947088698919/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (68985235140759/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-249014797839837/12730000000000000 : ℚ), (-60786741484769/2530000000000000 : ℚ), (-5975600747839/4238281250000 : ℚ)]
            pairSlope := ![(885639120289/4972656250000 : ℚ), (3803104536663/19765625000000 : ℚ), (10213881997839/4238281250000 : ℚ)]
            pairLower := ![(121/896 : ℚ), (153/928 : ℚ), (1447/1664 : ℚ)]
            pairUpper := ![(93/352 : ℚ), (89/348 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(380796726437/10000000000000 : ℚ),(190398363219/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(638752177229/5000000000000 : ℚ),(1277504354459/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4490439751/1000000000000 : ℚ),(44904397511/10000000000000 : ℚ)⟩, ⟨(38481973107/5000000000000 : ℚ),(15392789243/2000000000000 : ℚ)⟩, ⟨(6857267077587/10000000000000 : ℚ),(1714316769397/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5498810653/200000000000 : ℚ),(274940532651/10000000000000 : ℚ)⟩, ⟨(25181932721/1000000000000 : ℚ),(251819327211/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-5018082335109/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (26454625067981/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-236592080223659/12730000000000000 : ℚ), (-14472975694517/632500000000000 : ℚ), (-12261524332931/8476562500000 : ℚ)]
            pairSlope := ![(8339545789729/49726562500000 : ℚ), (3586406869107/19765625000000 : ℚ), (20738086832931/8476562500000 : ℚ)]
            pairLower := ![(121/896 : ℚ), (153/928 : ℚ), (1447/1664 : ℚ)]
            pairUpper := ![(93/352 : ℚ), (89/348 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(179217226253/5000000000000 : ℚ),(358434452507/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(240496591527/2000000000000 : ℚ),(300620739409/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(20313405877/5000000000000 : ℚ),(8125362351/2000000000000 : ℚ)⟩, ⟨(2813225151/400000000000 : ℚ),(8791328597/1250000000000 : ℚ)⟩, ⟨(54476200821/80000000000 : ℚ),(3404762551313/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(64309597677/2500000000000 : ℚ),(257238390709/10000000000000 : ℚ)⟩, ⟨(235222898619/10000000000000 : ℚ),(11761144931/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (1/32 : ℚ)
      (.cell
        { offset := ![(-4516406177/200000000000000 : ℚ), (-18635456080571/40000000000000 : ℚ), (-17/10 : ℚ), (-3652688158263/200000000000000 : ℚ)]
          slope := ![(-459079398603/200000000000000 : ℚ), (47804146382943/40000000000000 : ℚ), (27/10 : ℚ), (6219667718199/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-152339146759/414000000000000 : ℚ), (-7481031237049/1295000000000000 : ℚ), (-1194017650424463/1280000000000000 : ℚ)]
          pairSlope := ![(264622442051/7075195312500 : ℚ), (106827991633/1264648437500 : ℚ), (2985671911877/1600000000000 : ℚ)]
          pairLower := ![(7/704 : ℚ), (29/352 : ℚ), (579/800 : ℚ)]
          pairUpper := ![(1561/11264 : ℚ), (491/2816 : ℚ), (707/800 : ℚ)]
          anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(2740508247141/10000000000000 : ℚ),(1370254123571/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107432004653/10000000000000 : ℚ),(53716002327/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(138322182821/312500000000 : ℚ),(4426309850273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143973789773/2500000000000 : ℚ),(575895159093/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3920293/1000000000000 : ℚ),(39202931/10000000000000 : ℚ)⟩, ⟨(11825224729/10000000000000 : ℚ),(1182522473/1000000000000 : ℚ)⟩, ⟨(4177237394939/10000000000000 : ℚ),(208861869747/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(12038093553/2500000000000 : ℚ),(48152374213/10000000000000 : ℚ)⟩, ⟨(89518309553/10000000000000 : ℚ),(44759154777/5000000000000 : ℚ)⟩, ⟨(111920457919/156250000000 : ℚ),(7162909306817/10000000000000 : ℚ)⟩] }
        { offset := ![(-1510543073/80000000000000 : ℚ), (-37458347484723/80000000000000 : ℚ), (-7/4 : ℚ), (-1382933279823/80000000000000 : ℚ)]
          slope := ![(-151917472531/80000000000000 : ℚ), (3802891627469/3200000000000 : ℚ), (11/4 : ℚ), (11649455354559/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-172751493689/517500000000000 : ℚ), (-6953294457377/1295000000000000 : ℚ), (-1215827882898227/1280000000000000 : ℚ)]
          pairSlope := ![(479496955729/14150390625000 : ℚ), (393770052929/5058593750000 : ℚ), (3008532477521/1600000000000 : ℚ)]
          pairLower := ![(7/704 : ℚ), (29/352 : ℚ), (579/800 : ℚ)]
          pairUpper := ![(1561/11264 : ℚ), (491/2816 : ℚ), (707/800 : ℚ)]
          anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(2675596248907/10000000000000 : ℚ),(668899062227/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98780948557/10000000000000 : ℚ),(49390474279/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(4321467758487/10000000000000 : ℚ),(540183469811/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(264760348967/5000000000000 : ℚ),(105904139587/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(31131123/10000000000000 : ℚ),(7782781/2500000000000 : ℚ)⟩, ⟨(10437636537/10000000000000 : ℚ),(5218818269/5000000000000 : ℚ)⟩, ⟨(4110253293643/10000000000000 : ℚ),(1027563323411/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(21810881731/5000000000000 : ℚ),(43621763463/10000000000000 : ℚ)⟩, ⟨(16406438323/2000000000000 : ℚ),(640876497/78125000000 : ℚ)⟩, ⟨(1779696442791/2500000000000 : ℚ),(1423757154233/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-348346939337/200000000000000 : ℚ), (-108161076590741/200000000000000 : ℚ), (-17/10 : ℚ), (-9104603008647/200000000000000 : ℚ)]
          slope := ![(7081688365533/200000000000000 : ℚ), (262549380647889/200000000000000 : ℚ), (27/10 : ℚ), (55268640730413/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1108561817603/109687500000000 : ℚ), (-1507056800861/64000000000000 : ℚ), (-2330455406308441/2350000000000000 : ℚ)]
          pairSlope := ![(842637161707/6855468750000 : ℚ), (950530734681/5000000000000 : ℚ), (355466341191/183593750000 : ℚ)]
          pairLower := ![(137/1408 : ℚ), (115/704 : ℚ), (1197/1600 : ℚ)]
          pairUpper := ![(625/2816 : ℚ), (179/704 : ℚ), (179/200 : ℚ)]
          anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(159060406751/500000000000 : ℚ),(3181208135021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(267782441429/10000000000000 : ℚ),(26778244143/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(4862025567553/10000000000000 : ℚ),(2431012783777/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1023493346859/10000000000000 : ℚ),(51174667343/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18531832379/10000000000000 : ℚ),(926591619/500000000000 : ℚ)⟩, ⟨(75065086479/10000000000000 : ℚ),(938313581/125000000000 : ℚ)⟩, ⟨(1142010932911/2500000000000 : ℚ),(913608746329/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(171738589053/10000000000000 : ℚ),(85869294527/5000000000000 : ℚ)⟩, ⟨(247888856421/10000000000000 : ℚ),(123944428211/5000000000000 : ℚ)⟩, ⟨(1852943615293/2500000000000 : ℚ),(7411774461173/10000000000000 : ℚ)⟩] }
        { offset := ![(-126270127561/80000000000000 : ℚ), (-8720449230351/16000000000000 : ℚ), (-7/4 : ℚ), (-701172672863/16000000000000 : ℚ)]
          slope := ![(2539833422621/80000000000000 : ℚ), (104719765597689/80000000000000 : ℚ), (11/4 : ℚ), (21056809028189/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2564301666233/270000000000000 : ℚ), (-3586940086901/160000000000000 : ℚ), (-475121835390519/470000000000000 : ℚ)]
          pairSlope := ![(60412439417/527343750000 : ℚ), (448030888877/2500000000000 : ℚ), (573706993241/293750000000 : ℚ)]
          pairLower := ![(137/1408 : ℚ), (115/704 : ℚ), (1197/1600 : ℚ)]
          pairUpper := ![(625/2816 : ℚ), (179/704 : ℚ), (179/200 : ℚ)]
          anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(622889230739/2000000000000 : ℚ),(97326442303/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50083762347/2000000000000 : ℚ),(31302351467/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(4759989345349/10000000000000 : ℚ),(95199786907/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(957127683099/10000000000000 : ℚ),(9571276831/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2061741781/1250000000000 : ℚ),(16493934249/10000000000000 : ℚ)⟩, ⟨(4285231273/625000000000 : ℚ),(68563700369/10000000000000 : ℚ)⟩, ⟨(4502243308913/10000000000000 : ℚ),(2251121654457/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(15928697287/1000000000000 : ℚ),(159286972871/10000000000000 : ℚ)⟩, ⟨(57871005899/2500000000000 : ℚ),(231484023597/10000000000000 : ℚ)⟩, ⟨(3685389137559/5000000000000 : ℚ),(7370778275119/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (127/128 : ℚ)
      (.split 2 (1/32 : ℚ)
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-5170846571929/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (7741215918603/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-10743779367102617/4324270000000000000 : ℚ), (-2627078987769807/449170000000000000 : ℚ), (-1643118849089047/1280000000000000 : ℚ)]
              pairSlope := ![(4948389112513/84458398437500 : ℚ), (5957450254833/70182812500000 : ℚ), (1812892087997/800000000000 : ℚ)]
              pairLower := ![(131/2800 : ℚ), (233/2800 : ℚ), (1379/1600 : ℚ)]
              pairUpper := ![(3525/22528 : ℚ), (491/2816 : ℚ), (1507/1600 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76041861351/5000000000000 : ℚ),(152083722703/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(358389625861/5000000000000 : ℚ),(716779251723/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(641572621/2500000000000 : ℚ),(513258097/2000000000000 : ℚ)⟩, ⟨(3037206431/2500000000000 : ℚ),(485953029/400000000000 : ℚ)⟩, ⟨(6694213595771/10000000000000 : ℚ),(1673553398943/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(66831084153/10000000000000 : ℚ),(33415542077/5000000000000 : ℚ)⟩, ⟨(89518309553/10000000000000 : ℚ),(44759154777/5000000000000 : ℚ)⟩, ⟨(1063388210471/1250000000000 : ℚ),(8507105683769/10000000000000 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-1970360242309/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (14592945878731/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-9876690664682037/4324270000000000000 : ℚ), (-1221059366219389/224585000000000000 : ℚ), (-1682746235575919/1280000000000000 : ℚ)]
              pairSlope := ![(2260322484343/42229199218750 : ℚ), (2745187190053/35091406250000 : ℚ), (1837027403141/800000000000 : ℚ)]
              pairLower := ![(131/2800 : ℚ), (233/2800 : ℚ), (1379/1600 : ℚ)]
              pairUpper := ![(3525/22528 : ℚ), (491/2816 : ℚ), (1507/1600 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70370008653/5000000000000 : ℚ),(140740017307/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4145723261/62500000000 : ℚ),(663315721761/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2752463/12500000000 : ℚ),(2201970401/10000000000000 : ℚ)⟩, ⟨(10728628237/10000000000000 : ℚ),(5364314119/5000000000000 : ℚ)⟩, ⟨(6644644948089/10000000000000 : ℚ),(664464494809/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(30455822659/5000000000000 : ℚ),(60911645319/10000000000000 : ℚ)⟩, ⟨(16406438323/2000000000000 : ℚ),(640876497/78125000000 : ℚ)⟩, ⟨(848167235123/1000000000000 : ℚ),(8481672351231/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-6270779275339/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (43703566190631/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-83273985526001/19247500000000000 : ℚ), (-2627078987769807/449170000000000000 : ℚ), (-133296596529/86328125000 : ℚ)]
              pairSlope := ![(91611172961/1202968750000 : ℚ), (5957450254833/70182812500000 : ℚ), (219624721529/86328125000 : ℚ)]
              pairLower := ![(13/200 : ℚ), (233/2800 : ℚ), (2979/3200 : ℚ)]
              pairUpper := ![(491/2816 : ℚ), (491/2816 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184434684567/10000000000000 : ℚ),(23054335571/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(404662649913/5000000000000 : ℚ),(809325299827/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(6235425043/10000000000000 : ℚ),(1558856261/2500000000000 : ℚ)⟩, ⟨(3037206431/2500000000000 : ℚ),(485953029/400000000000 : ℚ)⟩, ⟨(8243002227767/10000000000000 : ℚ),(1030375278471/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(89518309553/10000000000000 : ℚ),(44759154777/5000000000000 : ℚ)⟩, ⟨(89518309553/10000000000000 : ℚ),(44759154777/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-2398041016151/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (16536049804703/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-308616710348391/76990000000000000 : ℚ), (-1221059366219389/224585000000000000 : ℚ), (-109581482119/69062500000 : ℚ)]
              pairSlope := ![(842526117279/12029687500000 : ℚ), (2745187190053/35091406250000 : ℚ), (178643982119/69062500000 : ℚ)]
              pairLower := ![(13/200 : ℚ), (233/2800 : ℚ), (2979/3200 : ℚ)]
              pairUpper := ![(491/2816 : ℚ), (491/2816 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(171288644009/10000000000000 : ℚ),(17128864401/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(375819313743/5000000000000 : ℚ),(751638627487/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2719454113/5000000000000 : ℚ),(5438908227/10000000000000 : ℚ)⟩, ⟨(10728628237/10000000000000 : ℚ),(5364314119/5000000000000 : ℚ)⟩, ⟨(8213560178809/10000000000000 : ℚ),(821356017881/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(16406438323/2000000000000 : ℚ),(640876497/78125000000 : ℚ)⟩, ⟨(16406438323/2000000000000 : ℚ),(640876497/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-12249780251531/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (66621965943321/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2704558071835647/151990000000000000 : ℚ), (-1315474532996173/55535000000000000 : ℚ), (-178774525947/125937500000 : ℚ)]
            pairSlope := ![(3181873913141/18998750000000 : ℚ), (661751469687/3470937500000 : ℚ), (304712025947/125937500000 : ℚ)]
            pairLower := ![(733/5600 : ℚ), (919/5600 : ℚ), (2797/3200 : ℚ)]
            pairUpper := ![(179/704 : ℚ), (179/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72057530891/2000000000000 : ℚ),(45035956807/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1233740110061/10000000000000 : ℚ),(616870055031/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5159208407/1250000000000 : ℚ),(41273667257/10000000000000 : ℚ)⟩, ⟨(76005357801/10000000000000 : ℚ),(38002678901/5000000000000 : ℚ)⟩, ⟨(6952879740529/10000000000000 : ℚ),(695287974053/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(247888856421/10000000000000 : ℚ),(123944428211/5000000000000 : ℚ)⟩, ⟨(247888856421/10000000000000 : ℚ),(123944428211/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-4742951693659/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (25522173104021/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2564999862202097/151990000000000000 : ℚ), (-86378679921599/3830000000000000 : ℚ), (-28221264727/19375000000 : ℚ)]
            pairSlope := ![(3738356475161/23748437500000 : ℚ), (43025869733/239375000000 : ℚ), (47596264727/19375000000 : ℚ)]
            pairLower := ![(733/5600 : ℚ), (919/5600 : ℚ), (2797/3200 : ℚ)]
            pairUpper := ![(179/704 : ℚ), (179/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(338782263831/10000000000000 : ℚ),(42347782979/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232019755491/2000000000000 : ℚ),(72506173591/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4660460903/1250000000000 : ℚ),(1491347489/400000000000 : ℚ)⟩, ⟨(34719270093/5000000000000 : ℚ),(69438540187/10000000000000 : ℚ)⟩, ⟨(863280349093/1250000000000 : ℚ),(1381248558549/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(57871005899/2500000000000 : ℚ),(231484023597/10000000000000 : ℚ)⟩, ⟨(57871005899/2500000000000 : ℚ),(231484023597/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (1/32 : ℚ)
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-194943383719/8000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (37289746299087/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-395864524791/169750000000000 : ℚ), (-13422336266661/2435000000000000 : ℚ), (-3075106208772883/2390000000000000 : ℚ)]
              pairSlope := ![(92629267863/1657714843750 : ℚ), (193232288117/2377929687500 : ℚ), (42367543223593/18671875000000 : ℚ)]
              pairLower := ![(65/1408 : ℚ), (29/352 : ℚ), (2711/3136 : ℚ)]
              pairUpper := ![(6833/45056 : ℚ), (951/5632 : ℚ), (1475/1568 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143340723321/10000000000000 : ℚ),(71670361661/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69055085739/1000000000000 : ℚ),(690550857391/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2475362999/10000000000000 : ℚ),(2475363/10000000000 : ℚ)⟩, ⟨(11825224729/10000000000000 : ℚ),(1182522473/1000000000000 : ℚ)⟩, ⟨(1687230277697/2500000000000 : ℚ),(6748921110789/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(6142126073/1000000000000 : ℚ),(61421260731/10000000000000 : ℚ)⟩, ⟨(82091511317/10000000000000 : ℚ),(41045755659/5000000000000 : ℚ)⟩, ⟨(4239104294651/5000000000000 : ℚ),(8478208589303/10000000000000 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-1855053005551/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (14043554557769/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-101755309166479/47530000000000000 : ℚ), (-12461476238653/2435000000000000 : ℚ), (-125975618192017/95600000000000 : ℚ)]
              pairSlope := ![(295740574107/5802001953125 : ℚ), (711351069363/9511718750000 : ℚ), (2683319467073/1166992187500 : ℚ)]
              pairLower := ![(65/1408 : ℚ), (29/352 : ℚ), (2711/3136 : ℚ)]
              pairUpper := ![(6833/45056 : ℚ), (951/5632 : ℚ), (1475/1568 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132503786109/10000000000000 : ℚ),(13250378611/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(638343388989/10000000000000 : ℚ),(63834338899/1000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(66329153/312500000000 : ℚ),(2122532897/10000000000000 : ℚ)⟩, ⟨(10437636537/10000000000000 : ℚ),(5218818269/5000000000000 : ℚ)⟩, ⟨(167498928619/250000000000 : ℚ),(6699957144761/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(5589354637/1000000000000 : ℚ),(55893546371/10000000000000 : ℚ)⟩, ⟨(7510591557/1000000000000 : ℚ),(75105915571/10000000000000 : ℚ)⟩, ⟨(1056541130203/1250000000000 : ℚ),(67618632333/80000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-5911957386427/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (42111868970277/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-630631389177/155000000000000 : ℚ), (-13422336266661/2435000000000000 : ℚ), (-10272774196673/6640625000000 : ℚ)]
              pairSlope := ![(11006071483/151367187500 : ℚ), (193232288117/2377929687500 : ℚ), (16913399196673/6640625000000 : ℚ)]
              pairLower := ![(181/2816 : ℚ), (29/352 : ℚ), (5847/6272 : ℚ)]
              pairUpper := ![(951/5632 : ℚ), (951/5632 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(173881099599/10000000000000 : ℚ),(434702749/25000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6238795403/80000000000 : ℚ),(24370294543/312500000000 : ℚ)⟩]
              lowerPowers := ![⟨(6049562889/10000000000000 : ℚ),(604956289/1000000000000 : ℚ)⟩, ⟨(11825224729/10000000000000 : ℚ),(1182522473/1000000000000 : ℚ)⟩, ⟨(4137071469557/5000000000000 : ℚ),(1654828587823/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(82091511317/10000000000000 : ℚ),(41045755659/5000000000000 : ℚ)⟩, ⟨(82091511317/10000000000000 : ℚ),(41045755659/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-2258356472803/80000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (15916424678539/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-22172927192339/5890000000000000 : ℚ), (-12461476238653/2435000000000000 : ℚ), (-10556754205979/6640625000000 : ℚ)]
              pairSlope := ![(384076459569/5751953125000 : ℚ), (711351069363/9511718750000 : ℚ), (17197379205979/6640625000000 : ℚ)]
              pairLower := ![(181/2816 : ℚ), (29/352 : ℚ), (5847/6272 : ℚ)]
              pairUpper := ![(951/5632 : ℚ), (951/5632 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161311176627/10000000000000 : ℚ),(40327794157/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11304278891/156250000000 : ℚ),(28938953961/400000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1318458003/2500000000000 : ℚ),(5273832013/10000000000000 : ℚ)⟩, ⟨(10437636537/10000000000000 : ℚ),(5218818269/5000000000000 : ℚ)⟩, ⟨(1030645673393/1250000000000 : ℚ),(1649033077429/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(7510591557/1000000000000 : ℚ),(75105915571/10000000000000 : ℚ)⟩, ⟨(7510591557/1000000000000 : ℚ),(75105915571/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-2353299416839/40000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (12990947186673/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2304592053113/134000000000000 : ℚ), (-554128183991/24200000000000 : ℚ), (-86259481268341/60546875000000 : ℚ)]
            pairSlope := ![(213647575493/1308593750000 : ℚ), (159953411581/859375000000 : ℚ), (146806356268341/60546875000000 : ℚ)]
            pairLower := ![(367/2816 : ℚ), (115/704 : ℚ), (5497/6272 : ℚ)]
            pairUpper := ![(351/1408 : ℚ), (351/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(346073443651/10000000000000 : ℚ),(86518360913/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1202865480247/10000000000000 : ℚ),(150358185031/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4079342943/1000000000000 : ℚ),(40793429431/10000000000000 : ℚ)⟩, ⟨(75065086479/10000000000000 : ℚ),(938313581/125000000000 : ℚ)⟩, ⟨(700395191289/1000000000000 : ℚ),(7003951912891/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(11750924903/500000000000 : ℚ),(235018498061/10000000000000 : ℚ)⟩, ⟨(11750924903/500000000000 : ℚ),(235018498061/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-4552436228281/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (24864933562953/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-54601311879103/3350000000000000 : ℚ), (-2396488212661/110000000000000 : ℚ), (-17703054691079/12109375000000 : ℚ)]
            pairSlope := ![(2006476269919/13085937500000 : ℚ), (1712330933/9765625000 : ℚ), (29812429691079/12109375000000 : ℚ)]
            pairLower := ![(367/2816 : ℚ), (115/704 : ℚ), (5497/6272 : ℚ)]
            pairUpper := ![(351/1408 : ℚ), (351/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20323376019/625000000000 : ℚ),(65034803261/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1130224252861/10000000000000 : ℚ),(565112126431/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36841888843/10000000000000 : ℚ),(9210472211/2500000000000 : ℚ)⟩, ⟨(4285231273/625000000000 : ℚ),(68563700369/10000000000000 : ℚ)⟩, ⟨(1739478834411/2500000000000 : ℚ),(1391583067529/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(27406102809/1250000000000 : ℚ),(219248822473/10000000000000 : ℚ)⟩, ⟨(27406102809/1250000000000 : ℚ),(219248822473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell11Data) reserveBounds (by decide +kernel)

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![15/16,0,-1/16,1/2] : Fin 4 → ℝ) i) ((![1,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![15/16,0,-1/16,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![15/16,0,-1/16,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart051
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![15/16,0,-1/16,1/2] : Fin 4 → ℝ) i) ((![1,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfFarEta12CoverPart051.checkedPacket

#print axioms solution
