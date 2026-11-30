-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_008_region_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:08:17.766612+00:00
-- url     : https://prove2.me/submissions/96c65582-12aa-4593-a636-61504c27726d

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
namespace HlawkaHalfFarEta12CoverPart040
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 0 (7/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-91099411633/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (3043545521643/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(3729891013593/1915000000000000 : ℚ), (613696034759/170000000000000 : ℚ), (-118003409199/1906250000000 : ℚ)]
          pairSlope := ![(-2601449414069/29921875000000 : ℚ), (12958627427/265625000000 : ℚ), (2499020851177/4765625000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (-1/16 : ℚ), (1/8 : ℚ)]
          pairUpper := ![(31/1408 : ℚ), (13/64 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1339697229/5000000000000 : ℚ),(2679394459/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7045244263/1250000000000 : ℚ),(11272390821/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(167656119/5000000000000 : ℚ),(335312239/10000000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-32211965209/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (1064783354811/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6947625100863/3830000000000000 : ℚ), (112566284661/34000000000000 : ℚ), (-37020338054199/610000000000000 : ℚ)]
          pairSlope := ![(-242763180539/2992187500000 : ℚ), (119955902697/2656250000000 : ℚ), (121950114199/238281250000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (-1/16 : ℚ), (1/8 : ℚ)]
          pairUpper := ![(31/1408 : ℚ), (13/64 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17975427/78125000000 : ℚ),(2300854657/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(241996217/50000000000 : ℚ),(48399243401/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(27706863/1000000000000 : ℚ),(277068631/10000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-840136068913/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (12327298507611/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(122828435358531/21955000000000000 : ℚ), (613696034759/170000000000000 : ℚ), (-69287626497319/250000000000000 : ℚ)]
          pairSlope := ![(-10392571289793/343046875000000 : ℚ), (12958627427/265625000000 : ℚ), (3785313864827/3906250000000 : ℚ)]
          pairLower := ![(-4/21 : ℚ), (-1/16 : ℚ), (11/32 : ℚ)]
          pairUpper := ![(75/704 : ℚ), (13/64 : ℚ), (47/64 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12354942189/5000000000000 : ℚ),(24709884379/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7133853303/312500000000 : ℚ),(228283305697/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(113650115337/10000000000000 : ℚ),(56825057669/5000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(23671143131/10000000000000 : ℚ),(5917785783/2500000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-309541282047/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (35950641859/640000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(224353730824421/43910000000000000 : ℚ), (112566284661/34000000000000 : ℚ), (-34595384364079/125000000000000 : ℚ)]
          pairSlope := ![(-4818861015969/171523437500000 : ℚ), (119955902697/2656250000000 : ℚ), (117120341977/122070312500 : ℚ)]
          pairLower := ![(-4/21 : ℚ), (-1/16 : ℚ), (11/32 : ℚ)]
          pairUpper := ![(75/704 : ℚ), (13/64 : ℚ), (47/64 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22110091573/10000000000000 : ℚ),(11055045787/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102132505281/5000000000000 : ℚ),(204265010563/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(52303640713/5000000000000 : ℚ),(104607281427/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2116380063/1000000000000 : ℚ),(21163800631/10000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-4527748159299/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (35601027536853/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(6066905271243/1810000000000000 : ℚ), (-3066443816221/158000000000000 : ℚ), (-16127629660949/95000000000000 : ℚ)]
          pairSlope := ![(157865569653/3535156250000 : ℚ), (108251525877/493750000000 : ℚ), (113003872641/148437500000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (31/320 : ℚ), (41/160 : ℚ)]
          pairUpper := ![(137/704 : ℚ), (11/32 : ℚ), (43/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(133169063507/10000000000000 : ℚ),(33292265877/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(659278287719/10000000000000 : ℚ),(16481957193/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(18313511769/10000000000000 : ℚ),(1831351177/1000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩]
          upperPowers := ![⟨(12042020207/1000000000000 : ℚ),(120420202071/10000000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-1721068317651/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (13389309562783/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(5551076257141/1810000000000000 : ℚ), (-3663063887329/197500000000000 : ℚ), (-27981525641133/166250000000000 : ℚ)]
          pairSlope := ![(233364359723/5656250000000 : ℚ), (102836407171/493750000000 : ℚ), (778372888439/1039062500000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (31/320 : ℚ), (41/160 : ℚ)]
          pairUpper := ![(137/704 : ℚ), (11/32 : ℚ), (43/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122933451259/10000000000000 : ℚ),(6146672563/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(304302490063/5000000000000 : ℚ),(608604980127/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1629604509/1000000000000 : ℚ),(16296045091/10000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(22191504293/2000000000000 : ℚ),(55478760733/5000000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩] }
      )
      (.split 0 (13/16 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-369882385729/8000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (55811558850669/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(33296834970303/77470000000000000 : ℚ), (-3877878356263/181250000000000 : ℚ), (-900966304871009/2170000000000000 : ℚ)]
            pairSlope := ![(123996463366919/1210468750000000 : ℚ), (10196440210689/45312500000000 : ℚ), (403048481139/339062500000 : ℚ)]
            pairLower := ![(-11/2624 : ℚ), (2/19 : ℚ), (283/640 : ℚ)]
            pairUpper := ![(93/352 : ℚ), (11/32 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135986171223/5000000000000 : ℚ),(271972342447/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1033547386123/10000000000000 : ℚ),(258386846531/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3806781/10000000000000 : ℚ),(1903391/5000000000000 : ℚ)⟩, ⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(69026755977/625000000000 : ℚ),(1104428095633/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5498810653/200000000000 : ℚ),(274940532651/10000000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-3561742306637/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (21269769879303/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(6229584823349/15494000000000000 : ℚ), (-29670965718713/1450000000000000 : ℚ), (-452608700932939/1085000000000000 : ℚ)]
            pairSlope := ![(116013208471853/1210468750000000 : ℚ), (9690026132353/45312500000000 : ℚ), (4011649040253/3390625000000 : ℚ)]
            pairLower := ![(-11/2624 : ℚ), (2/19 : ℚ), (283/640 : ℚ)]
            pairUpper := ![(93/352 : ℚ), (11/32 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127205082379/5000000000000 : ℚ),(254410164759/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(483403860893/5000000000000 : ℚ),(966807721787/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(579041/2000000000000 : ℚ),(1447603/5000000000000 : ℚ)⟩, ⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(16566768183/156250000000 : ℚ),(1060273163713/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(64309597677/2500000000000 : ℚ),(257238390709/10000000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-7421367115661/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (9718787532033/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(394038297273/378800000000000 : ℚ), (-123914493475363/7222500000000000 : ℚ), (-8940588175169/20000000000000 : ℚ)]
            pairSlope := ![(6425075307189/73984375000000 : ℚ), (8847834022661/45140625000000 : ℚ), (3842082797843/3125000000000 : ℚ)]
            pairLower := ![(-1/84 : ℚ), (31/320 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(43/176 : ℚ), (13/41 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1091377517/50000000000 : ℚ),(218275503401/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(899887734447/10000000000000 : ℚ),(56242983403/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(18313511769/10000000000000 : ℚ),(1831351177/1000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(111288587761/5000000000000 : ℚ),(222577175523/10000000000000 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-2846910849297/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (18443861253103/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1834637433473/1894000000000000 : ℚ), (-4918066203937/300937500000000 : ℚ), (-8991925079863/20000000000000 : ℚ)]
            pairSlope := ![(4790528670081/59187500000000 : ℚ), (5582942256407/30093750000000 : ℚ), (3827153897559/3125000000000 : ℚ)]
            pairLower := ![(-1/84 : ℚ), (31/320 : ℚ), (15/32 : ℚ)]
            pairUpper := ![(43/176 : ℚ), (13/41 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50837693737/2500000000000 : ℚ),(203350774949/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(419178664843/5000000000000 : ℚ),(838357329687/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(1629604509/1000000000000 : ℚ),(16296045091/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(51858317821/2500000000000 : ℚ),(41486654257/2000000000000 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-1/16 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 0 (13/16 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (13/16 : ℚ)

private def cell100LeftUpper : Fin 4 → ℚ := Function.update cell10LeftUpper 3 (3/4 : ℚ)
private def cell100RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell1000Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-4012552487413/200000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (32993713228437/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(143411038553/30000000000000 : ℚ), (54560961307/68187500000000 : ℚ), (-232464602478707/310000000000000 : ℚ)]
        pairSlope := ![(6205276651/346875000000 : ℚ), (10674473697459/170468750000000 : ℚ), (3995108158133/2421875000000 : ℚ)]
        pairLower := ![(-37/328 : ℚ), (-1/79 : ℚ), (5/8 : ℚ)]
        pairUpper := ![(37/224 : ℚ), (13/64 : ℚ), (111/128 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29504062407/2500000000000 : ℚ),(118016249629/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122198937883/2000000000000 : ℚ),(76374336177/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(552478361/200000000000 : ℚ),(27623918051/10000000000000 : ℚ)⟩, ⟨(15046547/2000000000000 : ℚ),(2351023/312500000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-1521826224489/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (12380988922137/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(2994900133001/690000000000000 : ℚ), (4025889197147/5455000000000000 : ℚ), (-235846167761203/310000000000000 : ℚ)]
        pairSlope := ![(13180125485947/797812500000000 : ℚ), (2464370382437/42617187500000 : ℚ), (4012077407129/2421875000000 : ℚ)]
        pairLower := ![(-37/328 : ℚ), (-1/79 : ℚ), (5/8 : ℚ)]
        pairUpper := ![(37/224 : ℚ), (13/64 : ℚ), (111/128 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13587734147/1250000000000 : ℚ),(108701873177/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(562772223733/10000000000000 : ℚ),(281386111867/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3096076507/1250000000000 : ℚ),(24768612057/10000000000000 : ℚ)⟩, ⟨(12093597/2000000000000 : ℚ),(30233993/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-2431790398707/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (24070779752157/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(98196845336131/29247500000000000 : ℚ), (1331292832391/650000000000000 : ℚ), (-13780477028927/25000000000000 : ℚ)]
          pairSlope := ![(3803236018923/228496093750000 : ℚ), (1308695113249/40625000000000 : ℚ), (198627354367/146484375000 : ℚ)]
          pairLower := ![(-13/136 : ℚ), (-1/19 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(419/2816 : ℚ), (49/304 : ℚ), (393/512 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71523247019/10000000000000 : ℚ),(3576162351/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89151036119/2000000000000 : ℚ),(111438795149/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(17664119683/10000000000000 : ℚ),(4416029921/2500000000000 : ℚ)⟩, ⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(58340440741/10000000000000 : ℚ),(29170220371/5000000000000 : ℚ)⟩, ⟨(72405363857/10000000000000 : ℚ),(36202681929/5000000000000 : ℚ)⟩, ⟨(4895882557259/10000000000000 : ℚ),(244794127863/500000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-913782421451/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (8949249605461/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(177297120165739/58495000000000000 : ℚ), (241318570969/130000000000000 : ℚ), (-97304456628289/175000000000000 : ℚ)]
          pairSlope := ![(872629297023/57124023437500 : ℚ), (47915179583/1625000000000 : ℚ), (1388219135369/1025390625000 : ℚ)]
          pairLower := ![(-13/136 : ℚ), (-1/19 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(419/2816 : ℚ), (49/304 : ℚ), (393/512 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65270172959/10000000000000 : ℚ),(407938581/62500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16271362919/400000000000 : ℚ),(25424004561/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(15707686353/10000000000000 : ℚ),(7853843177/5000000000000 : ℚ)⟩, ⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10607884197/2000000000000 : ℚ),(26519710493/5000000000000 : ℚ)⟩, ⟨(66090169417/10000000000000 : ℚ),(33045084709/5000000000000 : ℚ)⟩, ⟨(4831557148859/10000000000000 : ℚ),(241577857443/500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-4145651069329/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (33678622391247/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(176272986325789/59370000000000000 : ℚ), (1331292832391/650000000000000 : ℚ), (-105737314380349/133000000000000 : ℚ)]
          pairSlope := ![(20608884729323/463828125000000 : ℚ), (1308695113249/40625000000000 : ℚ), (549371236137/324707031250 : ℚ)]
          pairLower := ![(-31/544 : ℚ), (-1/19 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(269/1408 : ℚ), (49/304 : ℚ), (649/768 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60965456901/5000000000000 : ℚ),(121930913803/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62367819243/1000000000000 : ℚ),(623678192431/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(546348251/1250000000000 : ℚ),(4370786009/10000000000000 : ℚ)⟩, ⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(114578725737/10000000000000 : ℚ),(57289362869/5000000000000 : ℚ)⟩, ⟨(72405363857/10000000000000 : ℚ),(36202681929/5000000000000 : ℚ)⟩, ⟨(6347246828661/10000000000000 : ℚ),(3173623414331/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-1573256474787/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (12645642592671/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(53730631201199/19790000000000000 : ℚ), (241318570969/130000000000000 : ℚ), (-268395632424323/332500000000000 : ℚ)]
          pairSlope := ![(792338026689/19326171875000 : ℚ), (47915179583/1625000000000 : ℚ), (4416078513447/2597656250000 : ℚ)]
          pairLower := ![(-31/544 : ℚ), (-1/19 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(269/1408 : ℚ), (49/304 : ℚ), (649/768 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112375462483/10000000000000 : ℚ),(28093865621/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57480193603/1000000000000 : ℚ),(574801936031/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(946864191/2500000000000 : ℚ),(757491353/2000000000000 : ℚ)⟩, ⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(26369474673/2500000000000 : ℚ),(105477898693/10000000000000 : ℚ)⟩, ⟨(66090169417/10000000000000 : ℚ),(33045084709/5000000000000 : ℚ)⟩, ⟨(6294040905669/10000000000000 : ℚ),(629404090567/1000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell100LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1000Data) reserveBounds (by decide +kernel)

private def cell1001Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (25/32 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-7909313484963/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (50581816300629/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(280914157231/155000000000000 : ℚ), (0 : ℚ), (-22715644599017/19375000000000 : ℚ)]
            pairSlope := ![(725844285441/12593750000000 : ℚ), (135195152957/2031250000000 : ℚ), (519629095017/242187500000 : ℚ)]
            pairLower := ![(-13/432 : ℚ), (0 : ℚ), (13/16 : ℚ)]
            pairUpper := ![(13/64 : ℚ), (13/64 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232626867203/10000000000000 : ℚ),(58156716801/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(936700301863/10000000000000 : ℚ),(117087537733/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(779544541/10000000000000 : ℚ),(389772271/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩]
            upperPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-607534386401/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (19221014290533/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(517020431781/310000000000000 : ℚ), (0 : ℚ), (-74323112989277/62000000000000 : ℚ)]
            pairSlope := ![(3352979739357/62968750000000 : ℚ), (62419357599/1015625000000 : ℚ), (657153582037/302734375000 : ℚ)]
            pairLower := ![(-13/432 : ℚ), (0 : ℚ), (13/16 : ℚ)]
            pairUpper := ![(13/64 : ℚ), (13/64 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21697656657/1000000000000 : ℚ),(216976566571/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(873682467751/10000000000000 : ℚ),(109210308469/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(327140203/5000000000000 : ℚ),(654280407/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-2170958624689/40000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (61738722722511/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3186409827969/5318750000000000 : ℚ), (0 : ℚ), (-465495069633/312500000000 : ℚ)]
            pairSlope := ![(1901826085509/20776367187500 : ℚ), (135195152957/2031250000000 : ℚ), (777995069633/312500000000 : ℚ)]
            pairLower := ![(17/2592 : ℚ), (0 : ℚ), (29/32 : ℚ)]
            pairUpper := ![(27/112 : ℚ), (13/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79814655319/2500000000000 : ℚ),(319258621277/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(571654840023/5000000000000 : ℚ),(1143309680047/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2549339/2000000000000 : ℚ),(1593337/1250000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(214680946823/10000000000000 : ℚ),(26835118353/1250000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-4193432021083/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (23598559793039/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11874778779301/21275000000000000 : ℚ), (0 : ℚ), (-1434124654877/937500000000 : ℚ)]
            pairSlope := ![(28340161595739/332421875000000 : ℚ), (62419357599/1015625000000 : ℚ), (2371624654877/937500000000 : ℚ)]
            pairLower := ![(17/2592 : ℚ), (0 : ℚ), (29/32 : ℚ)]
            pairUpper := ![(27/112 : ℚ), (13/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(299530858647/10000000000000 : ℚ),(37441357331/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(536330904387/5000000000000 : ℚ),(42906472351/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9913757/10000000000000 : ℚ),(4956879/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7997620281/400000000000 : ℚ),(99970253513/5000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-6274135497823/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (43718292306801/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(149430259273723/67777000000000000 : ℚ), (4407321972209/6379375000000000 : ℚ), (-1698041393233939/1442500000000000 : ℚ)]
            pairSlope := ![(118851562239241/2647539062500000 : ℚ), (344386926906273/6379375000000000 : ℚ), (48473256481783/22539062500000 : ℚ)]
            pairLower := ![(-29/656 : ℚ), (-1/79 : ℚ), (991/1216 : ℚ)]
            pairUpper := ![(4003/21632 : ℚ), (121/648 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184533396993/10000000000000 : ℚ),(92266698497/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(809598005681/10000000000000 : ℚ),(404799002841/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2202085757/10000000000000 : ℚ),(1101042879/5000000000000 : ℚ)⟩, ⟨(15046547/2000000000000 : ℚ),(2351023/312500000000 : ℚ)⟩, ⟨(1151087162419/2000000000000 : ℚ),(22482171141/39062500000 : ℚ)⟩]
            upperPowers := ![⟨(105118722131/10000000000000 : ℚ),(26279680533/2500000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-479869652183/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (16541785609943/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(819461653807343/406662000000000000 : ℚ), (32379287177759/51035000000000000 : ℚ), (-3472621408399629/2885000000000000 : ℚ)]
            pairSlope := ![(656390195105021/15885234375000000 : ℚ), (316698052010679/6379375000000000 : ℚ), (49044965318033/22539062500000 : ℚ)]
            pairLower := ![(-29/656 : ℚ), (-1/79 : ℚ), (991/1216 : ℚ)]
            pairUpper := ![(4003/21632 : ℚ), (121/648 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34276403727/2000000000000 : ℚ),(42845504659/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(375949672953/5000000000000 : ℚ),(751899345907/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(58878801/312500000000 : ℚ),(1884121633/10000000000000 : ℚ)⟩, ⟨(12093597/2000000000000 : ℚ),(30233993/5000000000000 : ℚ)⟩, ⟨(5696855696569/10000000000000 : ℚ),(569685569657/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(96614991181/10000000000000 : ℚ),(48307495591/5000000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-1735462478433/40000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (53620983254979/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(93054432114731/127672500000000000 : ℚ), (4407321972209/6379375000000000 : ℚ), (-8743891709737/5859375000000 : ℚ)]
            pairSlope := ![(583831252673903/7979531250000000 : ℚ), (344386926906273/6379375000000000 : ℚ), (14603266709737/5859375000000 : ℚ)]
            pairLower := ![(-13/1312 : ℚ), (-1/79 : ℚ), (2207/2432 : ℚ)]
            pairUpper := ![(149/676 : ℚ), (121/648 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63803767589/2500000000000 : ℚ),(255215070357/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(248245292847/2500000000000 : ℚ),(992981171389/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(38835213/10000000000000 : ℚ),(19417607/5000000000000 : ℚ)⟩, ⟨(15046547/2000000000000 : ℚ),(2351023/312500000000 : ℚ)⟩, ⟨(769422104583/1000000000000 : ℚ),(7694221045831/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(168557020427/10000000000000 : ℚ),(42139255107/2500000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-3338355760513/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (20410890815843/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(43107294103211/63836250000000000 : ℚ), (32379287177759/51035000000000000 : ℚ), (-3367445217361/2197265625000 : ℚ)]
            pairSlope := ![(541331995809631/7979531250000000 : ℚ), (316698052010679/6379375000000000 : ℚ), (5564710842361/2197265625000 : ℚ)]
            pairLower := ![(-13/1312 : ℚ), (-1/79 : ℚ), (2207/2432 : ℚ)]
            pairUpper := ![(149/676 : ℚ), (121/648 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59613495723/2500000000000 : ℚ),(238453982893/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(231941941089/2500000000000 : ℚ),(927767764357/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(30833737/10000000000000 : ℚ),(15416869/5000000000000 : ℚ)⟩, ⟨(12093597/2000000000000 : ℚ),(30233993/5000000000000 : ℚ)⟩, ⟨(7656963855847/10000000000000 : ℚ),(957120481981/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(31256390203/2000000000000 : ℚ),(19535243877/1250000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (25/32 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-7229535656161/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (47799240099111/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(34589043979663/1112090000000000000 : ℚ), (1546820761867/837500000000000 : ℚ), (-14897774649730851/13630000000000000 : ℚ)]
            pairSlope := ![(365340416332177/4344101562500000 : ℚ), (24521554503877/732812500000000 : ℚ), (3421353272188/1663818359375 : ℚ)]
            pairLower := ![(-1/2704 : ℚ), (-7/148 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(657/2816 : ℚ), (49/304 : ℚ), (8963/9728 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4252668033/200000000000 : ℚ),(212633401651/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(442585556473/5000000000000 : ℚ),(885171112947/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2707/5000000000000 : ℚ),(1083/2000000000000 : ℚ)⟩, ⟨(2642762139/10000000000000 : ℚ),(132138107/500000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(196525242817/10000000000000 : ℚ),(98262621409/5000000000000 : ℚ)⟩, ⟨(72405363857/10000000000000 : ℚ),(36202681929/5000000000000 : ℚ)⟩, ⟨(4008026252327/5000000000000 : ℚ),(1603210500931/2000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-2771977720593/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (18133436928321/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1005039513771/34752812500000000 : ℚ), (5610477054007/3350000000000000 : ℚ), (-7606692364603171/6815000000000000 : ℚ)]
            pairSlope := ![(33969907054941/434410156250000 : ℚ), (44866409188491/1465625000000000 : ℚ), (5531603673303/2662109375000 : ℚ)]
            pairLower := ![(-1/2704 : ℚ), (-7/148 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(657/2816 : ℚ), (49/304 : ℚ), (8963/9728 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49499602153/2500000000000 : ℚ),(197998408613/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164849426621/2000000000000 : ℚ),(412123566553/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3647/10000000000000 : ℚ),(57/156250000000 : ℚ)⟩, ⟨(113440961/500000000000 : ℚ),(2268819221/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(182732155637/10000000000000 : ℚ),(91366077819/5000000000000 : ℚ)⟩, ⟨(66090169417/10000000000000 : ℚ),(33045084709/5000000000000 : ℚ)⟩, ⟨(1596658511667/2000000000000 : ℚ),(7796184139/9765625000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-10572707852841/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (12144723185097/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-29029094415201/5576000000000000 : ℚ), (1546820761867/837500000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
            pairSlope := ![(22770759548251/174250000000000 : ℚ), (24521554503877/732812500000000 : ℚ), (1342821273109/546875000000 : ℚ)]
            pairLower := ![(223/5408 : ℚ), (-7/148 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(97/352 : ℚ), (49/304 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31096199567/1000000000000 : ℚ),(310961995671/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1124511406027/10000000000000 : ℚ),(281127851507/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(912418517/5000000000000 : ℚ),(364967407/2000000000000 : ℚ)⟩, ⟨(2642762139/10000000000000 : ℚ),(132138107/500000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(308048069259/10000000000000 : ℚ),(15402403463/500000000000 : ℚ)⟩, ⟨(72405363857/10000000000000 : ℚ),(36202681929/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-816493099427/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (23199237886451/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-682973623423981/139400000000000000 : ℚ), (5610477054007/3350000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
            pairSlope := ![(534027237712683/4356250000000000 : ℚ), (44866409188491/1465625000000000 : ℚ), (545576375371/218750000000 : ℚ)]
            pairLower := ![(223/5408 : ℚ), (-7/148 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(97/352 : ℚ), (49/304 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58320935673/2000000000000 : ℚ),(145802339183/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52725540651/500000000000 : ℚ),(1054510813021/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1555920831/10000000000000 : ℚ),(24311263/156250000000 : ℚ)⟩, ⟨(113440961/500000000000 : ℚ),(2268819221/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(36102722871/1250000000000 : ℚ),(288821782969/10000000000000 : ℚ)⟩, ⟨(66090169417/10000000000000 : ℚ),(33045084709/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-5764136481239/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (8289158613579/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3398320294677/2759375000000000 : ℚ), (1393569846499/770000000000000 : ℚ), (-21965739910208929/19895000000000000 : ℚ)]
            pairSlope := ![(1775158651057/26947021484375 : ℚ), (106591517397/3850000000000 : ℚ), (160768588815291/77714843750000 : ℚ)]
            pairLower := ![(-5/272 : ℚ), (-1/19 : ℚ), (239/304 : ℚ)]
            pairUpper := ![(1195/5632 : ℚ), (3/20 : ℚ), (1417/1536 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169533425917/10000000000000 : ℚ),(84766712959/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(383757343221/5000000000000 : ℚ),(767514686443/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(206007471/10000000000000 : ℚ),(12875467/625000000000 : ℚ)⟩, ⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(1044589491333/2000000000000 : ℚ),(2611473728333/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(152091239647/10000000000000 : ℚ),(4752851239/312500000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(2010862253707/2500000000000 : ℚ),(8043449014829/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-2200856902927/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (15657333694013/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(10045677823343/8830000000000000 : ℚ), (16339344853/10000000000000 : ℚ), (-44870123757612837/39790000000000000 : ℚ)]
            pairSlope := ![(657204053099/10778808593750 : ℚ), (6315345571/250000000000 : ℚ), (81241592116263/38857421875000 : ℚ)]
            pairLower := ![(-5/272 : ℚ), (-1/19 : ℚ), (239/304 : ℚ)]
            pairUpper := ![(1195/5632 : ℚ), (3/20 : ℚ), (1417/1536 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(157204064493/10000000000000 : ℚ),(78602032247/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(711696986091/10000000000000 : ℚ),(177924246523/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(42173829/2500000000000 : ℚ),(168695317/10000000000000 : ℚ)⟩, ⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(322531317059/625000000000 : ℚ),(1032100214589/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(35186775599/2500000000000 : ℚ),(140747102397/10000000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(4005541626231/5000000000000 : ℚ),(8011083252463/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-8464880548361/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (52790671829871/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-57394719808349/27670000000000000 : ℚ), (1393569846499/770000000000000 : ℚ), (-3709106343079/2539062500000 : ℚ)]
            pairSlope := ![(44920207813041/432343750000000 : ℚ), (106591517397/3850000000000 : ℚ), (6248168843079/2539062500000 : ℚ)]
            pairLower := ![(11/544 : ℚ), (-1/19 : ℚ), (543/608 : ℚ)]
            pairUpper := ![(177/704 : ℚ), (3/20 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4979341499/200000000000 : ℚ),(248967074951/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(488802516943/5000000000000 : ℚ),(977605033887/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26646687/1000000000000 : ℚ),(266466871/10000000000000 : ℚ)⟩, ⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(7369192066071/10000000000000 : ℚ),(921149008259/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(240481481913/10000000000000 : ℚ),(120240740957/5000000000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-651026808493/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (20085610397391/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6706867904057/3458750000000000 : ℚ), (16339344853/10000000000000 : ℚ), (-30462159302609/20312500000000 : ℚ)]
            pairSlope := ![(8385883425491/86468750000000 : ℚ), (6315345571/250000000000 : ℚ), (50774659302609/20312500000000 : ℚ)]
            pairLower := ![(11/544 : ℚ), (-1/19 : ℚ), (543/608 : ℚ)]
            pairUpper := ![(177/704 : ℚ), (3/20 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11625478723/500000000000 : ℚ),(232509574461/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91298229079/1000000000000 : ℚ),(912982290791/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(219246621/10000000000000 : ℚ),(109623311/5000000000000 : ℚ)⟩, ⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(1831912377597/2500000000000 : ℚ),(7327649510389/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(112220364293/5000000000000 : ℚ),(224440728587/10000000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell100RightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1001Data) reserveBounds (by decide +kernel)

private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  covered_rational_split 3 cell1000Proof cell1001Proof

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (3/4 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 3 (3/4 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-1834736591341/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (20158279017201/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(18605120672937/6250000000000000 : ℚ), (1701398943/1062500000000 : ℚ), (-870867701731581/1270000000000000 : ℚ)]
          pairSlope := ![(-430894154649/48828125000000 : ℚ), (3413460821303/85000000000000 : ℚ), (3824296421463/2480468750000 : ℚ)]
          pairLower := ![(-11/84 : ℚ), (-3/82 : ℚ), (61/96 : ℚ)]
          pairUpper := ![(13/128 : ℚ), (7/41 : ℚ), (205/256 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1349071023/250000000000 : ℚ),(53962840921/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(373301463281/10000000000000 : ℚ),(186650731641/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5165545491/1250000000000 : ℚ),(41324363929/10000000000000 : ℚ)⟩, ⟨(660541321/5000000000000 : ℚ),(1321082643/10000000000000 : ℚ)⟩, ⟨(734849214011/2500000000000 : ℚ),(587879371209/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(676609797/80000000000 : ℚ),(42288112313/5000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-685842820527/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (1491125250109/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(3344676081859/1250000000000000 : ℚ), (968520967/664062500000 : ℚ), (-881804256607607/1270000000000000 : ℚ)]
          pairSlope := ![(-19711592817/2441406250000 : ℚ), (1564196088223/42500000000000 : ℚ), (383218868211/248046875000 : ℚ)]
          pairLower := ![(-11/84 : ℚ), (-3/82 : ℚ), (61/96 : ℚ)]
          pairUpper := ![(13/128 : ℚ), (7/41 : ℚ), (205/256 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48988772893/10000000000000 : ℚ),(24494386447/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(338892102297/10000000000000 : ℚ),(169446051149/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18665165791/5000000000000 : ℚ),(37330331583/10000000000000 : ℚ)⟩, ⟨(1119683701/10000000000000 : ℚ),(559841851/5000000000000 : ℚ)⟩, ⟨(1436749847659/5000000000000 : ℚ),(2873499695319/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(77421931907/10000000000000 : ℚ),(19355482977/2500000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-2884737240837/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (26803787220027/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(48730115894767/15830000000000000 : ℚ), (1701398943/1062500000000 : ℚ), (-4567300216627/5000000000000 : ℚ)]
          pairSlope := ![(248905272189/24734375000000 : ℚ), (3413460821303/85000000000000 : ℚ), (14361087373/7812500000 : ℚ)]
          pairLower := ![(-17/168 : ℚ), (-3/82 : ℚ), (93/128 : ℚ)]
          pairUpper := ![(43/320 : ℚ), (7/41 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21211303241/2500000000000 : ℚ),(16969042593/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49636643/1000000000 : ℚ),(496366430001/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1287529073/625000000000 : ℚ),(20600465169/10000000000000 : ℚ)⟩, ⟨(660541321/5000000000000 : ℚ),(1321082643/10000000000000 : ℚ)⟩, ⟨(844242164727/2000000000000 : ℚ),(1055302705909/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(22152864593/5000000000000 : ℚ),(44305729187/10000000000000 : ℚ)⟩, ⟨(676609797/80000000000 : ℚ),(42288112313/5000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-1087418273687/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (9996922602909/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(5480025305879/1978750000000000 : ℚ), (968520967/664062500000 : ℚ), (-743790940717/800000000000 : ℚ)]
          pairSlope := ![(455787344439/49468750000000 : ℚ), (1564196088223/42500000000000 : ℚ), (867852509081/468750000000 : ℚ)]
          pairLower := ![(-17/168 : ℚ), (-3/82 : ℚ), (93/128 : ℚ)]
          pairUpper := ![(43/320 : ℚ), (7/41 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77672733833/10000000000000 : ℚ),(38836366917/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(454405572859/10000000000000 : ℚ),(22720278643/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18371051263/10000000000000 : ℚ),(71761919/39062500000 : ℚ)⟩, ⟨(1119683701/10000000000000 : ℚ),(559841851/5000000000000 : ℚ)⟩, ⟨(259645445737/625000000000 : ℚ),(4154327131793/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(20037605261/5000000000000 : ℚ),(40075210523/10000000000000 : ℚ)⟩, ⟨(77421931907/10000000000000 : ℚ),(19355482977/2500000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-1432918434451/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (17252867742147/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(458387104442003/143970000000000000 : ℚ), (4840119937583/2550000000000000 : ℚ), (-991563200801749/1690000000000000 : ℚ)]
          pairSlope := ![(-1581622603/8998125000000 : ℚ), (1704927936199/79687500000000 : ℚ), (2030119958787/1444091796875 : ℚ)]
          pairLower := ![(-41/344 : ℚ), (-1/16 : ℚ), (7/12 : ℚ)]
          pairUpper := ![(167/1408 : ℚ), (11/79 : ℚ), (1589/2048 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8428931967/2000000000000 : ℚ),(10536164959/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15974877539/500000000000 : ℚ),(319497550781/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16024283599/5000000000000 : ℚ),(32048567199/10000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(31630590823/10000000000000 : ℚ),(3953823853/1250000000000 : ℚ)⟩, ⟨(3048225703/625000000000 : ℚ),(48771611249/10000000000000 : ℚ)⟩, ⟨(2520076099931/5000000000000 : ℚ),(5040152199863/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-106638575531/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (6351904575489/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(412089067892543/143970000000000000 : ℚ), (42653306523/25000000000000 : ℚ), (-125159914169731/211250000000000 : ℚ)]
          pairSlope := ![(-181025769617/1124765625000000 : ℚ), (60892550541/3125000000000 : ℚ), (8115973132101/5776367187500 : ℚ)]
          pairLower := ![(-41/344 : ℚ), (-1/16 : ℚ), (7/12 : ℚ)]
          pairUpper := ![(167/1408 : ℚ), (11/79 : ℚ), (1589/2048 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7617041109/2000000000000 : ℚ),(19042602773/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288722935249/10000000000000 : ℚ),(1154891741/40000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2881508393/1000000000000 : ℚ),(28815083931/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(28432365601/10000000000000 : ℚ),(14216182801/5000000000000 : ℚ)⟩, ⟨(44193193229/10000000000000 : ℚ),(4419319323/1000000000000 : ℚ)⟩, ⟨(497660702739/1000000000000 : ℚ),(4976607027391/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-2491386833179/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (195524290071/1600000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(19436051204187/6087500000000000 : ℚ), (4840119937583/2550000000000000 : ℚ), (-345215678071461/417500000000000 : ℚ)]
          pairSlope := ![(8115637513203/380468750000000 : ℚ), (1704927936199/79687500000000 : ℚ), (2823994432859/1630859375000 : ℚ)]
          pairLower := ![(-119/1376 : ℚ), (-1/16 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(109/704 : ℚ), (11/79 : ℚ), (871/1024 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73276083327/10000000000000 : ℚ),(572469401/78125000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28287657707/625000000000 : ℚ),(452602523313/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13480531769/10000000000000 : ℚ),(1348053177/1000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(32476959901/5000000000000 : ℚ),(64953919803/10000000000000 : ℚ)⟩, ⟨(3048225703/625000000000 : ℚ),(48771611249/10000000000000 : ℚ)⟩, ⟨(3230049217767/5000000000000 : ℚ),(1292019687107/2000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-936596536369/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (1818159214047/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(21081051778081/7305000000000000 : ℚ), (42653306523/25000000000000 : ℚ), (-1402993060882853/1670000000000000 : ℚ)]
          pairSlope := ![(139658899039/7133789062500 : ℚ), (60892550541/3125000000000 : ℚ), (567884116111/326171875000 : ℚ)]
          pairLower := ![(-119/1376 : ℚ), (-1/16 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(109/704 : ℚ), (11/79 : ℚ), (871/1024 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16724938149/2500000000000 : ℚ),(66899752597/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51652250399/1250000000000 : ℚ),(413218003193/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11927610553/10000000000000 : ℚ),(5963805277/5000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(59169521433/10000000000000 : ℚ),(29584760717/5000000000000 : ℚ)⟩, ⟨(44193193229/10000000000000 : ℚ),(4419319323/1000000000000 : ℚ)⟩, ⟨(1281607502731/2000000000000 : ℚ),(801004689207/1250000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (3/4 : ℚ)
private def cell1011RightLower : Fin 4 → ℚ := Function.update cell101RightLower 1 (3/4 : ℚ)

private def cell10110Data : CertificateTree :=
  (.split 0 (27/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-4869948422583/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (7454445290289/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(71706985262293/29902500000000000 : ℚ), (7197084414559/6455000000000000 : ℚ), (-16442977275973/13906250000000 : ℚ)]
          pairSlope := ![(10004990233/299025000000 : ℚ), (69402557565803/1613750000000000 : ℚ), (7496415360651/3476562500000 : ℚ)]
          pairLower := ![(-77/1328 : ℚ), (-4/161 : ℚ), (157/192 : ℚ)]
          pairUpper := ![(107/640 : ℚ), (7/41 : ℚ), (239/256 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143233777133/10000000000000 : ℚ),(71616888567/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(690226415767/10000000000000 : ℚ),(86278301971/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4580260251/10000000000000 : ℚ),(1145065063/2500000000000 : ℚ)⟩, ⟨(464656601/10000000000000 : ℚ),(232328301/5000000000000 : ℚ)⟩, ⟨(1161570943447/2000000000000 : ℚ),(1451963679309/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(39959521063/5000000000000 : ℚ),(79919042127/10000000000000 : ℚ)⟩, ⟨(676609797/80000000000 : ℚ),(42288112313/5000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-1853643333889/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (14036762457817/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(260371610582159/119610000000000000 : ℚ), (656626298373/645500000000000 : ℚ), (-538075545564371/445000000000000 : ℚ)]
          pairSlope := ![(2868047964001/93445312500000 : ℚ), (63564048449223/1613750000000000 : ℚ), (1517077984041/695312500000 : ℚ)]
          pairLower := ![(-77/1328 : ℚ), (-4/161 : ℚ), (157/192 : ℚ)]
          pairUpper := ![(107/640 : ℚ), (7/41 : ℚ), (239/256 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33100773819/2500000000000 : ℚ),(132403095277/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(638034657173/10000000000000 : ℚ),(319017328587/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1986208299/5000000000000 : ℚ),(3972416599/10000000000000 : ℚ)⟩, ⟨(386272523/10000000000000 : ℚ),(96568131/2500000000000 : ℚ)⟩, ⟨(5749706353941/10000000000000 : ℚ),(2874853176971/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(18270501523/2500000000000 : ℚ),(73082006093/10000000000000 : ℚ)⟩, ⟨(77421931907/10000000000000 : ℚ),(19355482977/2500000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-6797521644147/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (45980345080521/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(5765291539223/3751250000000000 : ℚ), (7197084414559/6455000000000000 : ℚ), (-4088711403659/2734375000000 : ℚ)]
          pairSlope := ![(167463331749/2930664062500 : ℚ), (69402557565803/1613750000000000 : ℚ), (6823086403659/2734375000000 : ℚ)]
          pairLower := ![(-69/2656 : ℚ), (-4/161 : ℚ), (349/384 : ℚ)]
          pairUpper := ![(1/5 : ℚ), (7/41 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199927107179/10000000000000 : ℚ),(9996355359/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(851487871861/10000000000000 : ℚ),(425743935931/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(524175543/10000000000000 : ℚ),(65521943/1250000000000 : ℚ)⟩, ⟨(464656601/10000000000000 : ℚ),(232328301/5000000000000 : ℚ)⟩, ⟨(3862818932723/5000000000000 : ℚ),(7725637865447/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(25930505547/2000000000000 : ℚ),(16206565967/1250000000000 : ℚ)⟩, ⟨(676609797/80000000000 : ℚ),(42288112313/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-2603360903903/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (17423516384197/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(21215783650233/15005000000000000 : ℚ), (656626298373/645500000000000 : ℚ), (-2099599410877/1367187500000 : ℚ)]
          pairSlope := ![(9892867753001/187562500000000 : ℚ), (63564048449223/1613750000000000 : ℚ), (3466786910877/1367187500000 : ℚ)]
          pairLower := ![(-69/2656 : ℚ), (-4/161 : ℚ), (349/384 : ℚ)]
          pairUpper := ![(1/5 : ℚ), (7/41 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185954350277/10000000000000 : ℚ),(92977175139/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(791978017463/10000000000000 : ℚ),(98997252183/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1746899/40000000000 : ℚ),(436724751/10000000000000 : ℚ)⟩, ⟨(386272523/10000000000000 : ℚ),(96568131/2500000000000 : ℚ)⟩, ⟨(7688808726081/10000000000000 : ℚ),(3844404363041/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(119627902497/10000000000000 : ℚ),(59813951249/5000000000000 : ℚ)⟩, ⟨(77421931907/10000000000000 : ℚ),(19355482977/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-3682061142463/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (31255560465957/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(277130749226693/112850000000000000 : ℚ), (70601786464689/52190000000000000 : ℚ), (-5834600396689229/4910000000000000 : ℚ)]
          pairSlope := ![(20382897607989/881640625000000 : ℚ), (108832887591073/3261875000000000 : ℚ), (10369425080417/4794921875000 : ℚ)]
          pairLower := ![(-1/14 : ℚ), (-3/82 : ℚ), (893/1088 : ℚ)]
          pairUpper := ![(1091/7296 : ℚ), (103/664 : ℚ), (239/256 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108295915953/10000000000000 : ℚ),(54147957977/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(115761335059/2000000000000 : ℚ),(18087708603/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(660541321/5000000000000 : ℚ),(1321082643/10000000000000 : ℚ)⟩, ⟨(733349389081/1250000000000 : ℚ),(5866795112649/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(59128627499/10000000000000 : ℚ),(23651451/4000000000 : ℚ)⟩, ⟨(8160498803/1250000000000 : ℚ),(2611359617/400000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-1394260879267/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (11710087476417/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(124993166552549/56425000000000000 : ℚ), (31983150804857/26095000000000000 : ℚ), (-5967074978858561/4910000000000000 : ℚ)]
          pairSlope := ![(1165080499149/55102539062500 : ℚ), (49646449315167/1630937500000000 : ℚ), (5246682155989/2397460937500 : ℚ)]
          pairLower := ![(-1/14 : ℚ), (-3/82 : ℚ), (893/1088 : ℚ)]
          pairUpper := ![(1091/7296 : ℚ), (103/664 : ℚ), (239/256 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99590062803/10000000000000 : ℚ),(24897515701/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(532276703473/10000000000000 : ℚ),(266138351737/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(1119683701/10000000000000 : ℚ),(559841851/5000000000000 : ℚ)⟩, ⟨(290457138187/500000000000 : ℚ),(5809142763741/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(53769350993/10000000000000 : ℚ),(26884675497/5000000000000 : ℚ)⟩, ⟨(59475780457/10000000000000 : ℚ),(29737890229/5000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-5197154106643/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (7765990391277/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2002514407541/1010000000000000 : ℚ), (70601786464689/52190000000000000 : ℚ), (-4566247843381/3046875000000 : ℚ)]
          pairSlope := ![(5438857564149/126250000000000 : ℚ), (108832887591073/3261875000000000 : ℚ), (7613122843381/3046875000000 : ℚ)]
          pairLower := ![(-1/24 : ℚ), (-3/82 : ℚ), (1981/2176 : ℚ)]
          pairUpper := ![(41/228 : ℚ), (103/664 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152857473723/10000000000000 : ℚ),(38214368431/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(719073184377/10000000000000 : ℚ),(359536592189/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩, ⟨(660541321/5000000000000 : ℚ),(1321082643/10000000000000 : ℚ)⟩, ⟨(3880423111267/5000000000000 : ℚ),(1552169244507/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(48647702057/5000000000000 : ℚ),(19459080823/2000000000000 : ℚ)⟩, ⟨(8160498803/1250000000000 : ℚ),(2611359617/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-1980570894663/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (14641024029533/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(456981304321/252500000000000 : ℚ), (31983150804857/26095000000000000 : ℚ), (-1563275405229/1015625000000 : ℚ)]
          pairSlope := ![(4998641650407/126250000000000 : ℚ), (49646449315167/1630937500000000 : ℚ), (2578900405229/1015625000000 : ℚ)]
          pairLower := ![(-1/24 : ℚ), (-3/82 : ℚ), (1981/2176 : ℚ)]
          pairUpper := ![(41/228 : ℚ), (103/664 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141469349617/10000000000000 : ℚ),(70734674809/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(665501092251/10000000000000 : ℚ),(166375273063/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩, ⟨(1119683701/10000000000000 : ℚ),(559841851/5000000000000 : ℚ)⟩, ⟨(1931124910611/2500000000000 : ℚ),(1544899928489/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(17859313973/2000000000000 : ℚ),(44648284933/5000000000000 : ℚ)⟩, ⟨(59475780457/10000000000000 : ℚ),(29737890229/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell10110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10110Data) reserveBounds (by decide +kernel)

private def cell10111Data : CertificateTree :=
  (.split 0 (27/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-4501348060843/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (35470187424261/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(4698648875201/2431600000000000 : ℚ), (14143597135997/8090000000000000 : ℚ), (-1133208394101353/1015000000000000 : ℚ)]
          pairSlope := ![(23678945615963/474921875000000 : ℚ), (45447688017979/2022500000000000 : ℚ), (4128400494693/1982421875000 : ℚ)]
          pairLower := ![(-11/304 : ℚ), (-3/52 : ℚ), (19/24 : ℚ)]
          pairUpper := ![(269/1408 : ℚ), (11/79 : ℚ), (473/512 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132392590023/10000000000000 : ℚ),(16549073753/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(656855322671/10000000000000 : ℚ),(41053457667/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(128233523/1000000000000 : ℚ),(1282335231/10000000000000 : ℚ)⟩, ⟨(4518750471/10000000000000 : ℚ),(564843809/1250000000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(114578725737/10000000000000 : ℚ),(57289362869/5000000000000 : ℚ)⟩, ⟨(3048225703/625000000000 : ℚ),(48771611249/10000000000000 : ℚ)⟩, ⟨(8074138324023/10000000000000 : ℚ),(1009267290503/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-1710847942647/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (13338656911129/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(107654400792341/60790000000000000 : ℚ), (6357466745077/4045000000000000 : ℚ), (-1157648094638543/1015000000000000 : ℚ)]
          pairSlope := ![(10908927879157/237460937500000 : ℚ), (41362532427281/2022500000000000 : ℚ), (4173219956361/1982421875000 : ℚ)]
          pairLower := ![(-11/304 : ℚ), (-3/52 : ℚ), (19/24 : ℚ)]
          pairUpper := ![(269/1408 : ℚ), (11/79 : ℚ), (473/512 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122203424473/10000000000000 : ℚ),(61101712237/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(606302586869/10000000000000 : ℚ),(60630258687/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(543122173/5000000000000 : ℚ),(1086244347/10000000000000 : ℚ)⟩, ⟨(1959044313/5000000000000 : ℚ),(3918088627/10000000000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(26369474673/2500000000000 : ℚ),(105477898693/10000000000000 : ℚ)⟩, ⟨(44193193229/10000000000000 : ℚ),(4419319323/1000000000000 : ℚ)⟩, ⟨(8042216204139/10000000000000 : ℚ),(402110810207/500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-1328659236851/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (45320711367771/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(503530614891/11427500000000000 : ℚ), (14143597135997/8090000000000000 : ℚ), (-4583733508951/3125000000000 : ℚ)]
          pairSlope := ![(14350111982547/178554687500000 : ℚ), (45447688017979/2022500000000000 : ℚ), (7708733508951/3125000000000 : ℚ)]
          pairLower := ![(-1/1824 : ℚ), (-3/52 : ℚ), (43/48 : ℚ)]
          pairUpper := ![(5/22 : ℚ), (11/79 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195391064241/10000000000000 : ℚ),(97695532121/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26227263523/312500000000 : ℚ),(839272432737/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(627/400000000000 : ℚ),(3919/2500000000000 : ℚ)⟩, ⟨(4518750471/10000000000000 : ℚ),(564843809/1250000000000 : ℚ)⟩, ⟨(3715211081841/5000000000000 : ℚ),(7430422163683/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(183095543363/10000000000000 : ℚ),(45773885841/2500000000000 : ℚ)⟩, ⟨(3048225703/625000000000 : ℚ),(48771611249/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-2543213504787/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (3433252316307/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(46757279837/1142750000000000 : ℚ), (6357466745077/4045000000000000 : ℚ), (-941199985763/625000000000 : ℚ)]
          pairSlope := ![(10660379193717/142843750000000 : ℚ), (41362532427281/2022500000000000 : ℚ), (1566199985763/625000000000 : ℚ)]
          pairLower := ![(-1/1824 : ℚ), (-3/52 : ℚ), (43/48 : ℚ)]
          pairUpper := ![(5/22 : ℚ), (11/79 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181658107483/10000000000000 : ℚ),(45414526871/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(390142308671/5000000000000 : ℚ),(780284617343/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10769/10000000000000 : ℚ),(1077/1000000000000 : ℚ)⟩, ⟨(1959044313/5000000000000 : ℚ),(3918088627/10000000000000 : ℚ)⟩, ⟨(3694833345197/5000000000000 : ℚ),(1477933338079/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(170022007479/10000000000000 : ℚ),(4250550187/250000000000 : ℚ)⟩, ⟨(44193193229/10000000000000 : ℚ),(4419319323/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-3428583655051/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (29882967946497/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(112845344057867/49250000000000000 : ℚ), (411758094317/246500000000000 : ℚ), (-50178181725132471/44390000000000000 : ℚ)]
          pairSlope := ![(3429649182459/96191406250000 : ℚ), (5469984693649/308125000000000 : ℚ), (909476844011/433496093750 : ℚ)]
          pairLower := ![(-37/688 : ℚ), (-1/16 : ℚ), (217/272 : ℚ)]
          pairUpper := ![(87/512 : ℚ), (83/644 : ℚ), (1895/2048 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20168139147/2000000000000 : ℚ),(12605086967/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110677659061/2000000000000 : ℚ),(276694147653/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1869071331/5000000000000 : ℚ),(3738142663/10000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(543381990691/1000000000000 : ℚ),(5433819906911/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3339897039/400000000000 : ℚ),(10437178247/1250000000000 : ℚ)⟩, ⟨(7916787779/2000000000000 : ℚ),(2473996181/625000000000 : ℚ)⟩, ⟨(405437590053/500000000000 : ℚ),(8108751801061/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-259312921397/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (11181059103819/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(20511957978619/9850000000000000 : ℚ), (3686782752037/2465000000000000 : ℚ), (-25635798108991519/22195000000000000 : ℚ)]
          pairSlope := ![(629402515873/19238281250000 : ℚ), (4966338941081/308125000000000 : ℚ), (11494310816154/5418701171875 : ℚ)]
          pairLower := ![(-37/688 : ℚ), (-1/16 : ℚ), (217/272 : ℚ)]
          pairUpper := ![(87/512 : ℚ), (83/644 : ℚ), (1895/2048 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2315293941/250000000000 : ℚ),(92611757641/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15882186227/312500000000 : ℚ),(101645991853/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1614940553/5000000000000 : ℚ),(3229881107/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(5372788958989/10000000000000 : ℚ),(537278895899/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(76416220161/10000000000000 : ℚ),(38208110081/5000000000000 : ℚ)⟩, ⟨(35729638221/10000000000000 : ℚ),(17864819111/5000000000000 : ℚ)⟩, ⟨(8077332680437/10000000000000 : ℚ),(4038666340219/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (-5/32 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-275304922943653/200000000000000 : ℚ), (-17/10 : ℚ), (-653067057133/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (94560289577559/40000000000000 : ℚ), (27/10 : ℚ), (28979026067007/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(378002329/616000000000 : ℚ), (65085333867/147500000000000 : ℚ), (-791422697667/537109375000 : ℚ)]
            pairSlope := ![(6665852819/240625000000 : ℚ), (-14116501413/7375000000000 : ℚ), (1328532072667/537109375000 : ℚ)]
            pairLower := ![(-29/1376 : ℚ), (-1/16 : ℚ), (489/544 : ℚ)]
            pairUpper := ![(17/128 : ℚ), (67/1288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48019636553/5000000000000 : ℚ),(96039273107/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(2188895592073/2500000000000 : ℚ),(8755582368293/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53664863087/1000000000000 : ℚ),(536648630871/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(297992149/10000000000000 : ℚ),(5959843/200000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(7499233745567/10000000000000 : ℚ),(234351054549/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(3416875361/10000000000000 : ℚ),(1708437681/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-22583725833877/16000000000000 : ℚ), (-7/4 : ℚ), (-1233714991121/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (191871389193517/80000000000000 : ℚ), (11/4 : ℚ), (10833047525927/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(234059169577/423500000000000 : ℚ), (225765219071/590000000000000 : ℚ), (-26003140261359/17187500000000 : ℚ)]
            pairSlope := ![(1658124828489/66171875000000 : ℚ), (-7790089811/4609375000000 : ℚ), (43190640261359/17187500000000 : ℚ)]
            pairLower := ![(-29/1376 : ℚ), (-1/16 : ℚ), (489/544 : ℚ)]
            pairUpper := ![(17/128 : ℚ), (67/1288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22030624841/2500000000000 : ℚ),(17624499873/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8721426781523/10000000000000 : ℚ),(2180356695381/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(246205625589/5000000000000 : ℚ),(492411251179/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9827743/400000000000 : ℚ),(30711697/1250000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(29138180087/39062500000 : ℚ),(7459374102273/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(147369323/500000000000 : ℚ),(2947386461/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-7452770688287/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (1948932175563/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5653964334351/1250000000000000 : ℚ), (-4238836437351/7193125000000000 : ℚ), (-2961259408873/1987304687500 : ℚ)]
            pairSlope := ![(2819169806747/31738281250000 : ℚ), (99146110994/2809814453125 : ℚ), (4948564096373/1987304687500 : ℚ)]
            pairLower := ![(611/11008 : ℚ), (11/640 : ℚ), (3945/4352 : ℚ)]
            pairUpper := ![(13/64 : ℚ), (83/644 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(219199137889/10000000000000 : ℚ),(21919913789/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(225570853653/2500000000000 : ℚ),(902283414613/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2035487949/5000000000000 : ℚ),(4070975899/10000000000000 : ℚ)⟩, ⟨(171820239/10000000000000 : ℚ),(2147753/125000000000 : ℚ)⟩, ⟨(7671263954647/10000000000000 : ℚ),(958907994331/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7916787779/2000000000000 : ℚ),(2473996181/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-2859181142269/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (18494408611723/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2630730043809/625000000000000 : ℚ), (-30707480260781/57545000000000000 : ℚ), (-973149560731/635937500000 : ℚ)]
            pairSlope := ![(2608287435921/31738281250000 : ℚ), (716236879309/22478515625000 : ℚ), (1609087060731/635937500000 : ℚ)]
            pairLower := ![(611/11008 : ℚ), (11/640 : ℚ), (3945/4352 : ℚ)]
            pairUpper := ![(13/64 : ℚ), (83/644 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102113612223/5000000000000 : ℚ),(204227224447/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13135233389/156250000000 : ℚ),(840654936897/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3523020503/10000000000000 : ℚ),(440377563/1250000000000 : ℚ)⟩, ⟨(140228069/10000000000000 : ℚ),(14022807/1000000000000 : ℚ)⟩, ⟨(1908423874731/2500000000000 : ℚ),(305347819957/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(35729638221/10000000000000 : ℚ),(17864819111/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1011RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10111Data) reserveBounds (by decide +kernel)

private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell10110Proof cell10111Proof

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 0 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (13/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (13/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-16215458707359/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (3179559208023/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-14578256583007/1695000000000000 : ℚ), (-14053319228289/470000000000000 : ℚ), (-9116880456139/10468750000000 : ℚ)]
          pairSlope := ![(17581079811839/105937500000000 : ℚ), (20176581431287/80781250000000 : ℚ), (1883407541397/1046875000000 : ℚ)]
          pairLower := ![(71/1312 : ℚ), (11/79 : ℚ), (109/160 : ℚ)]
          pairUpper := ![(5/16 : ℚ), (11/32 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(476925256097/10000000000000 : ℚ),(238462628049/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(736009075931/5000000000000 : ℚ),(1472018151863/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7425167/19531250000 : ℚ),(760337101/2000000000000 : ℚ)⟩, ⟨(3048225703/625000000000 : ℚ),(48771611249/10000000000000 : ℚ)⟩, ⟨(3547542370987/10000000000000 : ℚ),(886885592747/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-6311102229177/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (30609955911469/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-552653060003/67800000000000 : ℚ), (-6742018162551/235000000000000 : ℚ), (-118698105014681/134000000000000 : ℚ)]
          pairSlope := ![(1660011609271/10593750000000 : ℚ), (9604126532391/40390625000000 : ℚ), (474001069879/261718750000 : ℚ)]
          pairLower := ![(71/1312 : ℚ), (11/79 : ℚ), (109/160 : ℚ)]
          pairUpper := ![(5/16 : ℚ), (11/32 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28174563523/625000000000 : ℚ),(450793016369/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1391361632339/10000000000000 : ℚ),(69568081617/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3285809739/10000000000000 : ℚ),(164290487/500000000000 : ℚ)⟩, ⟨(44193193229/10000000000000 : ℚ),(4419319323/1000000000000 : ℚ)⟩, ⟨(217506847757/625000000000 : ℚ),(3480109564113/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-12774028663457/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (68403203949051/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-85292831124333/8105000000000000 : ℚ), (-706212310053/38750000000000 : ℚ), (-527126524498229/770000000000000 : ℚ)]
            pairSlope := ![(4144226975449/25328125000000 : ℚ), (3776313335531/19375000000000 : ℚ), (2785506235357/1804687500000 : ℚ)]
            pairLower := ![(11/160 : ℚ), (2/19 : ℚ), (201/320 : ℚ)]
            pairUpper := ![(421/1408 : ℚ), (47/152 : ℚ), (207/256 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187853362697/5000000000000 : ℚ),(75141345079/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79170374941/625000000000 : ℚ),(1266725999057/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7254981289/10000000000000 : ℚ),(725498129/1000000000000 : ℚ)⟩, ⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(284920969581/1000000000000 : ℚ),(2849209695811/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(96000722037/2500000000000 : ℚ),(384002888149/10000000000000 : ℚ)⟩, ⟨(420423060121/10000000000000 : ℚ),(210211530061/5000000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-4949773420169/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (26224890254057/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-161611767911409/16210000000000000 : ℚ), (-5380952879207/310000000000000 : ℚ), (-6931961814257/10000000000000 : ℚ)]
            pairSlope := ![(3906787061221/25328125000000 : ℚ), (7143680267449/38750000000000 : ℚ), (18126286007/11718750000 : ℚ)]
            pairLower := ![(11/160 : ℚ), (2/19 : ℚ), (201/320 : ℚ)]
            pairUpper := ![(421/1408 : ℚ), (47/152 : ℚ), (207/256 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44194405537/1250000000000 : ℚ),(353555244297/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1192040466093/10000000000000 : ℚ),(596020233047/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3172999007/5000000000000 : ℚ),(1269199603/2000000000000 : ℚ)⟩, ⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(1391863742747/5000000000000 : ℚ),(556745497099/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(578413533/16000000000 : ℚ),(180754229063/5000000000000 : ℚ)⟩, ⟨(396459877529/10000000000000 : ℚ),(39645987753/1000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-128426369590001/200000000000000 : ℚ), (-17/10 : ℚ), (-16482741106787/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (292530257573211/200000000000000 : ℚ), (27/10 : ℚ), (80311441429629/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-32071632274039/1635000000000000 : ℚ), (-706212310053/38750000000000 : ℚ), (-529805649754313/581000000000000 : ℚ)]
            pairSlope := ![(2728719000073/12773437500000 : ℚ), (3776313335531/19375000000000 : ℚ), (8343506715531/4539062500000 : ℚ)]
            pairLower := ![(13/128 : ℚ), (2/19 : ℚ), (923/1280 : ℚ)]
            pairUpper := ![(235/704 : ℚ), (47/152 : ℚ), (335/384 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(377724616441/1000000000000 : ℚ),(3777246164411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(484786503139/10000000000000 : ℚ),(24239325157/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(169288343503/312500000000 : ℚ),(5417226992097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1487248915363/10000000000000 : ℚ),(371812228841/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(2067986403521/5000000000000 : ℚ),(4135972807043/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(103387264389/2000000000000 : ℚ),(258468160973/5000000000000 : ℚ)⟩, ⟨(420423060121/10000000000000 : ℚ),(210211530061/5000000000000 : ℚ)⟩, ⟨(6917141712219/10000000000000 : ℚ),(345857085611/500000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-51936566744969/80000000000000 : ℚ), (-7/4 : ℚ), (-1283414360751/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (117049517369983/80000000000000 : ℚ), (11/4 : ℚ), (30936037439571/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-61253824342111/3270000000000000 : ℚ), (-5380952879207/310000000000000 : ℚ), (-385175234223151/415000000000000 : ℚ)]
            pairSlope := ![(1294655568811/6386718750000 : ℚ), (7143680267449/38750000000000 : ℚ), (1200508514433/648437500000 : ℚ)]
            pairLower := ![(13/128 : ℚ), (2/19 : ℚ), (923/1280 : ℚ)]
            pairUpper := ![(235/704 : ℚ), (47/152 : ℚ), (335/384 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(463719345937/1250000000000 : ℚ),(3709754767497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91672454339/2000000000000 : ℚ),(28647641981/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2660216303863/5000000000000 : ℚ),(5320432607727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70309175999/500000000000 : ℚ),(1406183519981/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(2034451146839/5000000000000 : ℚ),(4068902293679/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(244670614623/5000000000000 : ℚ),(489341229247/10000000000000 : ℚ)⟩, ⟨(396459877529/10000000000000 : ℚ),(39645987753/1000000000000 : ℚ)⟩, ⟨(1374017765471/2000000000000 : ℚ),(1717522206839/2500000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-23933691119357/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (101569890001113/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-181853731458069/6890000000000000 : ℚ), (-14053319228289/470000000000000 : ℚ), (-2148384645497/1593750000000 : ℚ)]
          pairSlope := ![(2789577435681/10765625000000 : ℚ), (20176581431287/80781250000000 : ℚ), (3742134645497/1593750000000 : ℚ)]
          pairLower := ![(295/2624 : ℚ), (11/79 : ℚ), (269/320 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (11/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21997877867/312500000000 : ℚ),(140786418349/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1880923888909/10000000000000 : ℚ),(188092388891/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1710791633/625000000000 : ℚ),(27372666129/10000000000000 : ℚ)⟩, ⟨(3048225703/625000000000 : ℚ),(48771611249/10000000000000 : ℚ)⟩, ⟨(3128932677251/5000000000000 : ℚ),(6257865354503/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-1876492242189/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (39395977454779/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-43662403493867/1722500000000000 : ℚ), (-6742018162551/235000000000000 : ℚ), (-1101235419457/796875000000 : ℚ)]
          pairSlope := ![(26623191220817/107656250000000 : ℚ), (9604126532391/40390625000000 : ℚ), (1898110419457/796875000000 : ℚ)]
          pairLower := ![(295/2624 : ℚ), (11/79 : ℚ), (269/320 : ℚ)]
          pairUpper := ![(3/8 : ℚ), (11/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33508790039/500000000000 : ℚ),(670175800781/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(223840780993/1250000000000 : ℚ),(358145249589/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(12269588961/5000000000000 : ℚ),(24539177923/10000000000000 : ℚ)⟩, ⟨(44193193229/10000000000000 : ℚ),(4419319323/1000000000000 : ℚ)⟩, ⟨(1240755832217/2000000000000 : ℚ),(3101889580543/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (25/32 : ℚ)
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-22110563955713/200000000000000 : ℚ)]
              slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (96627226356207/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-754600726963377/20837200000000000 : ℚ), (-214953469198901/11215000000000000 : ℚ), (-3472324958455429/2947000000000000 : ℚ)]
              pairSlope := ![(229164081082651/813953125000000 : ℚ), (69376067507387/350468750000000 : ℚ), (24776264111457/11511718750000 : ℚ)]
              pairLower := ![(1619/10816 : ℚ), (65/592 : ℚ), (521/640 : ℚ)]
              pairUpper := ![(519/1408 : ℚ), (47/152 : ℚ), (4549/4864 : ℚ)]
              anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(325155352289/5000000000000 : ℚ),(650310704579/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(178939308067/1000000000000 : ℚ),(1789393080671/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(14822670961/2500000000000 : ℚ),(11858136769/2000000000000 : ℚ)⟩, ⟨(5136028801/2000000000000 : ℚ),(12840072003/5000000000000 : ℚ)⟩, ⟨(5738203197733/10000000000000 : ℚ),(2869101598867/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(675654538289/10000000000000 : ℚ),(67565453829/1000000000000 : ℚ)⟩, ⟨(420423060121/10000000000000 : ℚ),(210211530061/5000000000000 : ℚ)⟩, ⟨(8346230998939/10000000000000 : ℚ),(417311549947/500000000000 : ℚ)⟩] }
            { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-8655052289391/80000000000000 : ℚ)]
              slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (37423912748673/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-18164712317777583/520930000000000000 : ℚ), (-204826256506389/11215000000000000 : ℚ), (-8876649047555899/7367500000000000 : ℚ)]
              pairSlope := ![(1094665835700151/4069765625000000 : ℚ), (65636511563667/350468750000000 : ℚ), (12534556825489/5755859375000 : ℚ)]
              pairLower := ![(1619/10816 : ℚ), (65/592 : ℚ), (521/640 : ℚ)]
              pairUpper := ![(519/1408 : ℚ), (47/152 : ℚ), (4549/4864 : ℚ)]
              anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(618218020669/10000000000000 : ℚ),(61821802067/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1701086943121/10000000000000 : ℚ),(850543471561/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(26959725891/5000000000000 : ℚ),(53919451783/10000000000000 : ℚ)⟩, ⟨(22994662373/10000000000000 : ℚ),(11497331187/5000000000000 : ℚ)⟩, ⟨(5679483087347/10000000000000 : ℚ),(1419870771837/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(642766055171/10000000000000 : ℚ),(160691513793/2500000000000 : ℚ)⟩, ⟨(396459877529/10000000000000 : ℚ),(39645987753/1000000000000 : ℚ)⟩, ⟨(8318337155871/10000000000000 : ℚ),(259948036121/312500000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-27470875601769/200000000000000 : ℚ)]
              slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (110778731427519/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-13933210181610163/259795000000000000 : ℚ), (-214953469198901/11215000000000000 : ℚ), (-69322066057/46484375000 : ℚ)]
              pairSlope := ![(703532351218411/2029648437500000 : ℚ), (69376067507387/350468750000000 : ℚ), (115806441057/46484375000 : ℚ)]
              pairLower := ![(4003/21632 : ℚ), (65/592 : ℚ), (1161/1280 : ℚ)]
              pairUpper := ![(71/176 : ℚ), (47/152 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(403983464731/5000000000000 : ℚ),(807966929463/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1025728994699/5000000000000 : ℚ),(2051457989399/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(105118722131/10000000000000 : ℚ),(26279680533/2500000000000 : ℚ)⟩, ⟨(5136028801/2000000000000 : ℚ),(12840072003/5000000000000 : ℚ)⟩, ⟨(7683871178859/10000000000000 : ℚ),(384193558943/500000000000 : ℚ)⟩]
              upperPowers := ![⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩, ⟨(420423060121/10000000000000 : ℚ),(210211530061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-2159325753387/16000000000000 : ℚ)]
              slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (43077635426287/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-6749587848729607/129897500000000000 : ℚ), (-204826256506389/11215000000000000 : ℚ), (-203405571441/132812500000 : ℚ)]
              pairSlope := ![(675881149509709/2029648437500000 : ℚ), (65636511563667/350468750000000 : ℚ), (336218071441/132812500000 : ℚ)]
              pairLower := ![(4003/21632 : ℚ), (65/592 : ℚ), (1161/1280 : ℚ)]
              pairUpper := ![(71/176 : ℚ), (47/152 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(154237553813/2000000000000 : ℚ),(385593884533/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(979037168779/5000000000000 : ℚ),(1958074337559/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(96614991181/10000000000000 : ℚ),(48307495591/5000000000000 : ℚ)⟩, ⟨(22994662373/10000000000000 : ℚ),(11497331187/5000000000000 : ℚ)⟩, ⟨(955809187489/1250000000000 : ℚ),(7646473499913/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩, ⟨(396459877529/10000000000000 : ℚ),(39645987753/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-19549790246071/200000000000000 : ℚ)]
              slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (89421294051063/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-20994866881183/710000000000000 : ℚ), (-1610743687683/92500000000000 : ℚ), (-4089090284648441/3442000000000000 : ℚ)]
              pairSlope := ![(1207028682673/4770312500000 : ℚ), (6926337235019/37000000000000 : ℚ), (72703342010193/33613281250000 : ℚ)]
              pairLower := ![(43/320 : ℚ), (2/19 : ℚ), (995/1216 : ℚ)]
              pairUpper := ![(989/2816 : ℚ), (3/10 : ℚ), (719/768 : ℚ)]
              anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114998766153/2000000000000 : ℚ),(287496915383/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(827974944917/5000000000000 : ℚ),(331189977967/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(22152864593/5000000000000 : ℚ),(44305729187/10000000000000 : ℚ)⟩, ⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(2909187213057/5000000000000 : ℚ),(1163674885223/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(592955130401/10000000000000 : ℚ),(296477565201/5000000000000 : ℚ)⟩, ⟨(24216278639/625000000000 : ℚ),(15498418329/400000000000 : ℚ)⟩, ⟨(2092342220653/2500000000000 : ℚ),(8369368882613/10000000000000 : ℚ)⟩] }
            { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-7635228178799/80000000000000 : ℚ)]
              slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (34554186356943/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-20151467621283/710000000000000 : ℚ), (-6129308619097/370000000000000 : ℚ), (-10454874153994443/8605000000000000 : ℚ)]
              pairSlope := ![(718650236513/2981445312500 : ℚ), (6542599388541/37000000000000 : ℚ), (147146160305271/67226562500000 : ℚ)]
              pairLower := ![(43/320 : ℚ), (2/19 : ℚ), (995/1216 : ℚ)]
              pairUpper := ![(989/2816 : ℚ), (3/10 : ℚ), (719/768 : ℚ)]
              anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(545373441341/10000000000000 : ℚ),(272686720671/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(785322417203/5000000000000 : ℚ),(1570644834407/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(20037605261/5000000000000 : ℚ),(40075210523/10000000000000 : ℚ)⟩, ⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(5760313776053/10000000000000 : ℚ),(2880156888027/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(281364963993/5000000000000 : ℚ),(562729927987/10000000000000 : ℚ)⟩, ⟨(364824041797/10000000000000 : ℚ),(182412020899/5000000000000 : ℚ)⟩, ⟨(2085456340089/2500000000000 : ℚ),(8341825360357/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-24156500171229/200000000000000 : ℚ)]
              slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (102164219249697/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-16733989071639/380750000000000 : ℚ), (-1610743687683/92500000000000 : ℚ), (-12913843909131/8632812500000 : ℚ)]
              pairSlope := ![(7393236112383/23796875000000 : ℚ), (6926337235019/37000000000000 : ℚ), (21546656409131/8632812500000 : ℚ)]
              pairLower := ![(107/640 : ℚ), (2/19 : ℚ), (2211/2432 : ℚ)]
              pairUpper := ![(135/352 : ℚ), (3/10 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44405331197/625000000000 : ℚ),(710485299153/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(378385997221/2000000000000 : ℚ),(945964993053/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(39959521063/5000000000000 : ℚ),(79919042127/10000000000000 : ℚ)⟩, ⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(7731930904301/10000000000000 : ℚ),(3865965452151/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(752031415979/10000000000000 : ℚ),(37601570799/500000000000 : ℚ)⟩, ⟨(24216278639/625000000000 : ℚ),(15498418329/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-9471431740691/80000000000000 : ℚ)]
              slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (7926660156371/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-129281137889027/3046000000000000 : ℚ), (-6129308619097/370000000000000 : ℚ), (-26525806885633/17265625000000 : ℚ)]
              pairSlope := ![(3540698994041/11898437500000 : ℚ), (6542599388541/37000000000000 : ℚ), (43791431885633/17265625000000 : ℚ)]
              pairLower := ![(107/640 : ℚ), (2/19 : ℚ), (2211/2432 : ℚ)]
              pairUpper := ![(135/352 : ℚ), (3/10 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(676530838619/10000000000000 : ℚ),(33826541931/500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(900756835951/5000000000000 : ℚ),(1801513671903/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(18270501523/2500000000000 : ℚ),(73082006093/10000000000000 : ℚ)⟩, ⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(1923796948873/2500000000000 : ℚ),(7695187795493/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(358422729777/5000000000000 : ℚ),(143369091911/2000000000000 : ℚ)⟩, ⟨(364824041797/10000000000000 : ℚ),(182412020899/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 3 (3/4 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.cell
      { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-12511716581059/200000000000000 : ℚ)]
        slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (67515402172329/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-31978305179129/6170000000000000 : ℚ), (-273750219581/12500000000000 : ℚ), (-6089268496343/6875000000000 : ℚ)]
        pairSlope := ![(5318867443449/38562500000000 : ℚ), (17140955768843/81250000000000 : ℚ), (312081101637/171875000000 : ℚ)]
        pairLower := ![(13/336 : ℚ), (39/328 : ℚ), (265/384 : ℚ)]
        pairUpper := ![(781/2720 : ℚ), (13/41 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(367991664147/10000000000000 : ℚ),(91997916037/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1250285225413/10000000000000 : ℚ),(625142612707/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(192061809/1250000000000 : ℚ),(1536494473/10000000000000 : ℚ)⟩, ⟨(497548117/156250000000 : ℚ),(31843079489/10000000000000 : ℚ)⟩, ⟨(229588204251/625000000000 : ℚ),(3673411268017/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(344208626683/10000000000000 : ℚ),(86052156671/2500000000000 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
      { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-4846268376289/80000000000000 : ℚ)]
        slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (25874574941039/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-86659071329841/17738750000000000 : ℚ), (-65337293657/3125000000000 : ℚ), (-99126991035731/110000000000000 : ℚ)]
        pairSlope := ![(114983828455629/886937500000000 : ℚ), (8121630483047/40625000000000 : ℚ), (1571230617459/859375000000 : ℚ)]
        pairLower := ![(13/336 : ℚ), (39/328 : ℚ), (265/384 : ℚ)]
        pairUpper := ![(781/2720 : ℚ), (13/41 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86540506719/2500000000000 : ℚ),(346162026877/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(588058521387/5000000000000 : ℚ),(47044681711/400000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1305903861/10000000000000 : ℚ),(652951931/5000000000000 : ℚ)⟩, ⟨(28626918337/10000000000000 : ℚ),(14313459169/5000000000000 : ℚ)⟩, ⟨(3605913349073/10000000000000 : ℚ),(1802956674537/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(161694728479/5000000000000 : ℚ),(323389456959/10000000000000 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
    )
    (.split 0 (27/32 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-12218560024109/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (66515007387537/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-103673083381/11500000000000 : ℚ), (-247431080587309/15625000000000000 : ℚ), (-11822465965493053/14930000000000000 : ℚ)]
          pairSlope := ![(2487683545347/15381250000000 : ℚ), (172976180262977/976562500000000 : ℚ), (198483247543047/116640625000000 : ℚ)]
          pairLower := ![(107/1824 : ℚ), (21/208 : ℚ), (31/48 : ℚ)]
          pairUpper := ![(107/352 : ℚ), (23/79 : ℚ), (1903/2176 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44921176559/1250000000000 : ℚ),(359369412473/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(246351879213/2000000000000 : ℚ),(615879698033/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4726820909/10000000000000 : ℚ),(472682091/1000000000000 : ℚ)⟩, ⟨(4094973419/2000000000000 : ℚ),(2559358387/1250000000000 : ℚ)⟩, ⟨(1535660582071/5000000000000 : ℚ),(3071321164143/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(401486557009/10000000000000 : ℚ),(40148655701/1000000000000 : ℚ)⟩, ⟨(357332082797/10000000000000 : ℚ),(178666041399/5000000000000 : ℚ)⟩, ⟨(6963149547339/10000000000000 : ℚ),(348157477367/500000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-4730640075473/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (25479994266683/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-170750764279/20000000000000 : ℚ), (-94000550223011/6250000000000000 : ℚ), (-12005500977218863/14930000000000000 : ℚ)]
          pairSlope := ![(10200412346091/66875000000000 : ℚ), (65254528484483/390625000000000 : ℚ), (99748968141471/58320312500000 : ℚ)]
          pairLower := ![(107/1824 : ℚ), (21/208 : ℚ), (31/48 : ℚ)]
          pairUpper := ![(107/352 : ℚ), (23/79 : ℚ), (1903/2176 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(84475715633/2500000000000 : ℚ),(337902862533/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(144772694697/1250000000000 : ℚ),(1158181557577/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4101919141/10000000000000 : ℚ),(2050959571/5000000000000 : ℚ)⟩, ⟨(18256977879/10000000000000 : ℚ),(456424447/250000000000 : ℚ)⟩, ⟨(751227130303/2500000000000 : ℚ),(3004908521213/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(756559449/20000000000 : ℚ),(378279724501/10000000000000 : ℚ)⟩, ⟨(83987964631/2500000000000 : ℚ),(13438074341/400000000000 : ℚ)⟩, ⟨(3458316381027/5000000000000 : ℚ),(1383326552411/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-10801833042791/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (61548893541873/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2234599118281/330750000000000 : ℚ), (-19702836244963/1367000000000000 : ℚ), (-229295637411237/282500000000000 : ℚ)]
          pairSlope := ![(3737057316283/25839843750000 : ℚ), (358166021031/2135937500000 : ℚ), (1904112646951/1103515625000 : ℚ)]
          pairLower := ![(67/1376 : ℚ), (31/320 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(37/128 : ℚ), (13/46 : ℚ), (449/512 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63540194369/2000000000000 : ℚ),(158850485923/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1139794324849/10000000000000 : ℚ),(22795886497/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2858460503/10000000000000 : ℚ),(357307563/1250000000000 : ℚ)⟩, ⟨(18313511769/10000000000000 : ℚ),(1831351177/1000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(329762225709/10000000000000 : ℚ),(32976222571/1000000000000 : ℚ)⟩, ⟨(7015138117849/10000000000000 : ℚ),(140302762357/200000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-4172594503851/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (23523870164113/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4687220680027/735000000000000 : ℚ), (-37365660861909/2734000000000000 : ℚ), (-931766995935759/1130000000000000 : ℚ)]
          pairSlope := ![(48814744273/358886718750 : ℚ), (3372661257241/21359375000000 : ℚ), (3829154643637/2207031250000 : ℚ)]
          pairLower := ![(67/1376 : ℚ), (31/320 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(37/128 : ℚ), (13/46 : ℚ), (449/512 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(298042464559/10000000000000 : ℚ),(3725530807/125000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1069266825641/10000000000000 : ℚ),(534633412821/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(491513001/2000000000000 : ℚ),(1228782503/5000000000000 : ℚ)⟩, ⟨(1629604509/1000000000000 : ℚ),(16296045091/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(4837045891/156250000000 : ℚ),(12382837481/400000000000 : ℚ)⟩, ⟨(6969233973957/10000000000000 : ℚ),(3484616986979/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 0 (27/32 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-19584324829941/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (89520719200821/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5450500459549537/271432500000000000 : ℚ), (-299916147969431/12422500000000000 : ℚ), (-3154911007007/2324218750000 : ℚ)]
          pairSlope := ![(744996045298267/3392906250000000 : ℚ), (677149116459529/3105625000000000 : ℚ), (5479129757007/2324218750000 : ℚ)]
          pairLower := ![(535/5312 : ℚ), (83/644 : ℚ), (649/768 : ℚ)]
          pairUpper := ![(29/85 : ℚ), (13/41 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28800477691/500000000000 : ℚ),(576009553821/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1657791096311/10000000000000 : ℚ),(207223887039/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10170175249/5000000000000 : ℚ),(20340350499/10000000000000 : ℚ)⟩, ⟨(7916787779/2000000000000 : ℚ),(2473996181/625000000000 : ℚ)⟩, ⟨(6347246828661/10000000000000 : ℚ),(3173623414331/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(109666375599/2000000000000 : ℚ),(137082969499/2500000000000 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-1529793151381/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (34593736877183/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5209111376706161/271432500000000000 : ℚ), (-143309941511929/6211250000000000 : ℚ), (-646943978299/464843750000 : ℚ)]
          pairSlope := ![(707606716152809/3392906250000000 : ℚ), (51365599231737/248450000000000 : ℚ), (1111787728299/464843750000 : ℚ)]
          pairLower := ![(535/5312 : ℚ), (83/644 : ℚ), (649/768 : ℚ)]
          pairUpper := ![(29/85 : ℚ), (13/41 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13658867423/250000000000 : ℚ),(546354696921/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(786221292663/5000000000000 : ℚ),(1572442585327/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2266852337/1250000000000 : ℚ),(18134818697/10000000000000 : ℚ)⟩, ⟨(35729638221/10000000000000 : ℚ),(17864819111/5000000000000 : ℚ)⟩, ⟨(6294040905669/10000000000000 : ℚ),(629404090567/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(103925576943/2000000000000 : ℚ),(129906971179/2500000000000 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 2 (1/32 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-12839145979747/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (2744901821637/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-881221785569/80000000000000 : ℚ), (-164241170267291/12062000000000000 : ℚ), (-1038182505779/761718750000 : ℚ)]
            pairSlope := ![(6991362128751/50000000000000 : ℚ), (532606538629733/3769375000000000 : ℚ), (1799901255779/761718750000 : ℚ)]
            pairLower := ![(5/56 : ℚ), (39/328 : ℚ), (217/256 : ℚ)]
            pairUpper := ![(115/456 : ℚ), (305/1328 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(377621940579/10000000000000 : ℚ),(18881097029/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1270787880387/10000000000000 : ℚ),(317696970097/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7346514551/5000000000000 : ℚ),(14693029103/10000000000000 : ℚ)⟩, ⟨(497548117/156250000000 : ℚ),(31843079489/10000000000000 : ℚ)⟩, ⟨(6400197488441/10000000000000 : ℚ),(3200098744221/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(242481770139/10000000000000 : ℚ),(12124088507/500000000000 : ℚ)⟩, ⟨(188353963599/10000000000000 : ℚ),(470884909/25000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-4975474023601/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (1052458413303/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2701275305831/260000000000000 : ℚ), (-193737250807033/15077500000000000 : ℚ), (-2183629053/1562500000 : ℚ)]
            pairSlope := ![(4255756484049/32500000000000 : ℚ), (99619271427459/753875000000000 : ℚ), (3746129053/1562500000 : ℚ)]
            pairLower := ![(5/56 : ℚ), (39/328 : ℚ), (217/256 : ℚ)]
            pairUpper := ![(115/456 : ℚ), (305/1328 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88847750421/2500000000000 : ℚ),(71078200337/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(597987734831/5000000000000 : ℚ),(1195975469663/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(28626918337/10000000000000 : ℚ),(14313459169/5000000000000 : ℚ)⟩, ⟨(1586881043331/2500000000000 : ℚ),(253900966933/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(226342309873/10000000000000 : ℚ),(113171154937/5000000000000 : ℚ)⟩, ⟨(87498348551/5000000000000 : ℚ),(174996697103/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-21882714087743/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (95999073208353/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-69342932225127/1978000000000000 : ℚ), (-2256155773465657/58570000000000000 : ℚ), (-1643087913079/1180664062500 : ℚ)]
            pairSlope := ![(3950652747867/15453125000000 : ℚ), (94765254598781/366062500000000 : ℚ), (2823751975579/1180664062500 : ℚ)]
            pairLower := ![(19/112 : ℚ), (129/656 : ℚ), (7495/8704 : ℚ)]
            pairUpper := ![(37/114 : ℚ), (101/332 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(643609237873/10000000000000 : ℚ),(321804618937/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1777760614969/10000000000000 : ℚ),(177776061497/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10390969603/1250000000000 : ℚ),(3325110273/400000000000 : ℚ)⟩, ⟨(15483240671/1250000000000 : ℚ),(123865925369/10000000000000 : ℚ)⟩, ⟨(6677938852259/10000000000000 : ℚ),(333896942613/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(14974474067/312500000000 : ℚ),(95836634029/2000000000000 : ℚ)⟩, ⟨(201170774319/5000000000000 : ℚ),(402341548639/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-8564218798419/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (37173496365753/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-332942616043619/9890000000000000 : ℚ), (-2167547844832019/58570000000000000 : ℚ), (-4213431987451/2951660156250 : ℚ)]
            pairSlope := ![(150381176324043/618125000000000 : ℚ), (450741144737697/1830312500000000 : ℚ), (7165092143701/2951660156250 : ℚ)]
            pairLower := ![(19/112 : ℚ), (129/656 : ℚ), (7495/8704 : ℚ)]
            pairUpper := ![(37/114 : ℚ), (101/332 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(611729914171/10000000000000 : ℚ),(152932478543/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1689704380261/10000000000000 : ℚ),(844852190131/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76071650707/10000000000000 : ℚ),(19017912677/2500000000000 : ℚ)⟩, ⟨(11419212243/1000000000000 : ℚ),(114192122431/10000000000000 : ℚ)⟩, ⟨(53025535459/80000000000 : ℚ),(828523991547/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(56620853683/1250000000000 : ℚ),(90593365893/2000000000000 : ℚ)⟩, ⟨(94775057457/2500000000000 : ℚ),(379100229829/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (27/32 : ℚ)
      (.split 2 (1/32 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-14694731754377/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (74710078413399/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-466221457287887/23570000000000000 : ℚ), (-47424961949957/4692500000000000 : ℚ), (-1740667566641/1328125000000 : ℚ)]
            pairSlope := ![(71002102541403/368281250000000 : ℚ), (7061202984303/58656250000000 : ℚ), (3068792566641/1328125000000 : ℚ)]
            pairLower := ![(145/1216 : ℚ), (21/208 : ℚ), (79/96 : ℚ)]
            pairUpper := ![(13/44 : ℚ), (17/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216098996387/5000000000000 : ℚ),(17287919711/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(691759985309/5000000000000 : ℚ),(1383519970619/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(32090239153/10000000000000 : ℚ),(16045119577/5000000000000 : ℚ)⟩, ⟨(4094973419/2000000000000 : ℚ),(2559358387/1250000000000 : ℚ)⟩, ⟨(5908276577811/10000000000000 : ℚ),(1477069144453/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(18590660891/500000000000 : ℚ),(371813217821/10000000000000 : ℚ)⟩, ⟨(1263888983/80000000000 : ℚ),(39496530719/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-5708810760097/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (28717258590449/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-221970470363909/11785000000000000 : ℚ), (-44540951061031/4692500000000000 : ℚ), (-7134560137601/5312500000000 : ℚ)]
            pairSlope := ![(67082846753043/368281250000000 : ℚ), (32876404433613/293281250000000 : ℚ), (12447060137601/5312500000000 : ℚ)]
            pairLower := ![(145/1216 : ℚ), (21/208 : ℚ), (79/96 : ℚ)]
            pairUpper := ![(13/44 : ℚ), (17/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101943049287/2500000000000 : ℚ),(407772197149/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1305329935929/10000000000000 : ℚ),(130532993593/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2885324577/1000000000000 : ℚ),(28853245771/10000000000000 : ℚ)⟩, ⟨(18256977879/10000000000000 : ℚ),(456424447/250000000000 : ℚ)⟩, ⟨(1462744988533/2500000000000 : ℚ),(5850979954133/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(349823804397/10000000000000 : ℚ),(174911902199/5000000000000 : ℚ)⟩, ⟨(29261058231/2000000000000 : ℚ),(36576322789/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-24213361123019/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (102315566642157/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2221744622394537/44590000000000000 : ℚ), (-589885895871763/18215000000000000 : ℚ), (-3254006016499/2421875000000 : ℚ)]
            pairSlope := ![(6883096122221/21772460937500 : ℚ), (13318007675323/56921875000000 : ℚ), (5675881016499/2421875000000 : ℚ)]
            pairLower := ![(479/2432 : ℚ), (75/416 : ℚ), (161/192 : ℚ)]
            pairUpper := ![(4/11 : ℚ), (23/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(712157680087/10000000000000 : ℚ),(89019710011/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(378946543119/2000000000000 : ℚ),(473683178899/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6219768921/500000000000 : ℚ),(124395378421/10000000000000 : ℚ)⟩, ⟨(97974581817/10000000000000 : ℚ),(48987290909/5000000000000 : ℚ)⟩, ⟨(6216079322333/10000000000000 : ℚ),(3108039661167/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(162832741681/2500000000000 : ℚ),(26053238669/400000000000 : ℚ)⟩, ⟨(357332082797/10000000000000 : ℚ),(178666041399/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-1898827898441/16000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (39693742242297/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-429379715086157/8918000000000000 : ℚ), (-1130050213591633/36430000000000000 : ℚ), (-3335740346563/2421875000000 : ℚ)]
            pairSlope := ![(105443974512349/348359375000000 : ℚ), (126331456454931/569218750000000 : ℚ), (5757615346563/2421875000000 : ℚ)]
            pairLower := ![(479/2432 : ℚ), (75/416 : ℚ), (161/192 : ℚ)]
            pairUpper := ![(4/11 : ℚ), (23/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67815282087/1000000000000 : ℚ),(678152820871/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1804261011013/10000000000000 : ℚ),(902130505507/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22937856867/2000000000000 : ℚ),(7168080271/625000000000 : ℚ)⟩, ⟨(44965747709/5000000000000 : ℚ),(89931495419/10000000000000 : ℚ)⟩, ⟨(6161589768957/10000000000000 : ℚ),(3080794884479/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(154801477199/2500000000000 : ℚ),(619205908797/10000000000000 : ℚ)⟩, ⟨(83987964631/2500000000000 : ℚ),(13438074341/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (1/32 : ℚ)
        (.cell
          { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-12508634451921/200000000000000 : ℚ)]
            slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (67504929879753/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1049017850259/70000000000000 : ℚ), (-504396379570571/56090000000000000 : ℚ), (-1135732619243/859375000000 : ℚ)]
            pairSlope := ![(126425334107/765625000000 : ℚ), (19584415067371/175281250000000 : ℚ), (1995107619243/859375000000 : ℚ)]
            pairLower := ![(287/2752 : ℚ), (31/320 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(35/128 : ℚ), (265/1288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36790101329/1000000000000 : ℚ),(367901013291/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1250091294069/10000000000000 : ℚ),(125009129407/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(698361651/312500000000 : ℚ),(22347572833/10000000000000 : ℚ)⟩, ⟨(18313511769/10000000000000 : ℚ),(1831351177/1000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(301659357487/10000000000000 : ℚ),(18853709843/625000000000 : ℚ)⟩, ⟨(6997792069/500000000000 : ℚ),(139955841381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-4845052444159/80000000000000 : ℚ)]
            slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (25870443512287/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2698856030729/190000000000000 : ℚ), (-118171476544833/14022500000000000 : ℚ), (-2327868508511/1718750000000 : ℚ)]
            pairSlope := ![(1614115056049/10390625000000 : ℚ), (18196465261121/175281250000000 : ℚ), (4046618508511/1718750000000 : ℚ)]
            pairLower := ![(287/2752 : ℚ), (31/320 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(35/128 : ℚ), (265/1288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(346075174581/10000000000000 : ℚ),(173037587291/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(587964625279/5000000000000 : ℚ),(1175929250559/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9979574831/5000000000000 : ℚ),(19959149663/10000000000000 : ℚ)⟩, ⟨(1629604509/1000000000000 : ℚ),(16296045091/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(282722065763/10000000000000 : ℚ),(70680516441/2500000000000 : ℚ)⟩, ⟨(129317568451/10000000000000 : ℚ),(32329392113/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-21462149058317/200000000000000 : ℚ)]
            slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (94833228266253/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-370699368135799/8830000000000000 : ℚ), (-47182282508589/1561000000000000 : ℚ), (-36062443822139/26640625000000 : ℚ)]
            pairSlope := ![(4913640260089/17246093750000 : ℚ), (1090931642627/4878125000000 : ℚ), (62703068822139/26640625000000 : ℚ)]
            pairLower := ![(1009/5504 : ℚ), (113/640 : ℚ), (1835/2176 : ℚ)]
            pairUpper := ![(11/32 : ℚ), (13/46 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78904959773/1250000000000 : ℚ),(126247935637/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1756170893819/10000000000000 : ℚ),(87808544691/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(51244163131/5000000000000 : ℚ),(102488326263/10000000000000 : ℚ)⟩, ⟨(23150793241/2500000000000 : ℚ),(18520634593/2000000000000 : ℚ)⟩, ⟨(1577896046733/2500000000000 : ℚ),(6311584186933/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(329762225709/10000000000000 : ℚ),(32976222571/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-8396604573431/80000000000000 : ℚ)]
            slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (36708854418181/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-178557274329973/4415000000000000 : ℚ), (-18053581827007/624400000000000 : ℚ), (-462162044847/333007812500 : ℚ)]
            pairSlope := ![(2345246290157/8623046875000 : ℚ), (516714781311/2439062500000 : ℚ), (795169857347/333007812500 : ℚ)]
            pairLower := ![(1009/5504 : ℚ), (113/640 : ℚ), (1835/2176 : ℚ)]
            pairUpper := ![(11/32 : ℚ), (13/46 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(599757469529/10000000000000 : ℚ),(59975746953/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(333716858347/2000000000000 : ℚ),(208573036467/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(94153189753/10000000000000 : ℚ),(47076594877/5000000000000 : ℚ)⟩, ⟨(42456168227/5000000000000 : ℚ),(16982467291/2000000000000 : ℚ)⟩, ⟨(6258024200719/10000000000000 : ℚ),(78225302509/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4837045891/156250000000 : ℚ),(12382837481/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1/2,-1/4,0] : Fin 4 → ℝ) i) ((![7/8,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![3/4,1/2,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![7/8,1,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,1/2,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![7/8,1,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart040
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1/2,-1/4,0] : Fin 4 → ℝ) i) ((![7/8,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfFarEta12CoverPart040.checkedPacket

#print axioms solution
