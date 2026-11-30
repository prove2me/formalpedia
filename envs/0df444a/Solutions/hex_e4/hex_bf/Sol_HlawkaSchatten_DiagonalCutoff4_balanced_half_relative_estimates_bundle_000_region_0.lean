-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_000_region_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:17:38.527555+00:00
-- url     : https://prove2.me/submissions/a17ffecd-4723-4f0a-ae10-9f132253cbb9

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
namespace HlawkaHalfEta19FacesFirstPart000
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (19/100 : ℚ)
private def reserve : ℚ := (37/500 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/2 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 1 (1/4 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-9818381985663/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (2318341173813/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9157228103761/18687500000000 : ℚ), (-91070941203651687/290890000000000000 : ℚ), (-2256535501085971/11630000000000000 : ℚ)]
            pairSlope := ![(-27844728103761/18687500000000 : ℚ), (8619160437186129/9090312500000000 : ℚ), (151893747342999/181718750000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (129/281 : ℚ), (43/162 : ℚ)]
            pairUpper := ![(-181/480 : ℚ), (401/648 : ℚ), (617/864 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288775940753/10000000000000 : ℚ),(144387970377/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1073306098987/10000000000000 : ℚ),(268326524747/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152754905923/1250000000000 : ℚ),(244407849477/2000000000000 : ℚ)⟩, ⟨(27840324359/1000000000000 : ℚ),(278403243591/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(179605991353/2500000000000 : ℚ),(718423965413/10000000000000 : ℚ)⟩, ⟨(136838181667/500000000000 : ℚ),(2736763633341/10000000000000 : ℚ)⟩, ⟨(1007216535237/2500000000000 : ℚ),(4028866140949/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-3786002649293/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (22112515408511/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-9259807323667/18687500000000 : ℚ), (-71018651333503/227257812500000 : ℚ), (-448665782126813/2326000000000000 : ℚ)]
            pairSlope := ![(-27947307323667/18687500000000 : ℚ), (8515401630236019/9090312500000000 : ℚ), (299786559813027/363437500000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (129/281 : ℚ), (43/162 : ℚ)]
            pairUpper := ![(-181/480 : ℚ), (401/648 : ℚ), (617/864 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135214380331/5000000000000 : ℚ),(270428760663/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4020457347/40000000000 : ℚ),(1005114336751/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1175382779487/10000000000000 : ℚ),(36730711859/312500000000 : ℚ)⟩, ⟨(65134633159/2500000000000 : ℚ),(260538532637/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(68423089211/1000000000000 : ℚ),(684230892111/10000000000000 : ℚ)⟩, ⟨(2671872675403/10000000000000 : ℚ),(667968168851/2500000000000 : ℚ)⟩, ⟨(3961607172303/10000000000000 : ℚ),(247600448269/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-4970347509523/40000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (104005806473961/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-33850493783079/372500000000000 : ℚ), (-91070941203651687/290890000000000000 : ℚ), (-1040240666212609/2335000000000000 : ℚ)]
            pairSlope := ![(-6838801111131/9312500000000 : ℚ), (8619160437186129/9090312500000000 : ℚ), (14575686463827/11675000000000 : ℚ)]
            pairLower := ![(-3/4 : ℚ), (129/281 : ℚ), (97/216 : ℚ)]
            pairUpper := ![(-31/240 : ℚ), (401/648 : ℚ), (1049/1296 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(730933457281/10000000000000 : ℚ),(365466728641/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1926033453221/10000000000000 : ℚ),(963016726611/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(152754905923/1250000000000 : ℚ),(244407849477/2000000000000 : ℚ)⟩, ⟨(230297142899/2000000000000 : ℚ),(17991964289/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(39820455241/10000000000000 : ℚ),(19910227621/5000000000000 : ℚ)⟩, ⟨(136838181667/500000000000 : ℚ),(2736763633341/10000000000000 : ℚ)⟩, ⟨(565015437617/1000000000000 : ℚ),(5650154376171/10000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-9749146081133/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (40368927149749/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-134063122631511/1490000000000000 : ℚ), (-71018651333503/227257812500000 : ℚ), (-418658887038171/934000000000000 : ℚ)]
            pairSlope := ![(-13492184428563/18625000000000 : ℚ), (8515401630236019/9090312500000000 : ℚ), (363238845113871/291875000000000 : ℚ)]
            pairLower := ![(-3/4 : ℚ), (129/281 : ℚ), (97/216 : ℚ)]
            pairUpper := ![(-31/240 : ℚ), (401/648 : ℚ), (1049/1296 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(348183788611/5000000000000 : ℚ),(696367577223/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1834951234079/10000000000000 : ℚ),(11468445213/62500000000 : ℚ)⟩]
            lowerPowers := ![⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(1175382779487/10000000000000 : ℚ),(36730711859/312500000000 : ℚ)⟩, ⟨(6914399537/62500000000 : ℚ),(1106303925921/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(35947090359/10000000000000 : ℚ),(898677259/250000000000 : ℚ)⟩, ⟨(2671872675403/10000000000000 : ℚ),(667968168851/2500000000000 : ℚ)⟩, ⟨(5590734112511/10000000000000 : ℚ),(21838805127/39062500000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-652414751161/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (10512797477121/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-345597257677339/775312500000000 : ℚ), (-26621959099931747/133190000000000000 : ℚ), (0 : ℚ)]
            pairSlope := ![(-1120909757677339/775312500000000 : ℚ), (9727614541063503/13319000000000000 : ℚ), (27186962857911/74570312500000 : ℚ)]
            pairLower := ![(-1 : ℚ), (43/119 : ℚ), (0 : ℚ)]
            pairUpper := ![(-1327/3808 : ℚ), (315/562 : ℚ), (1909/3456 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(383773383/200000000000 : ℚ),(19188669151/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194681434761/10000000000000 : ℚ),(97340717381/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
            upperPowers := ![⟨(290295135809/5000000000000 : ℚ),(580590271619/10000000000000 : ℚ)⟩, ⟨(2094837999361/10000000000000 : ℚ),(1047418999681/5000000000000 : ℚ)⟩, ⟨(402769820117/2000000000000 : ℚ),(1006924550293/5000000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-47850766843/16000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (3814461491643/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-87286158984527/193828125000000 : ℚ), (-13184310567483723/66595000000000000 : ℚ), (0 : ℚ)]
            pairSlope := ![(-281114283984527/193828125000000 : ℚ), (5962742631915097/8324375000000000 : ℚ), (52784000130249/149140625000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (43/119 : ℚ), (0 : ℚ)]
            pairUpper := ![(-1327/3808 : ℚ), (315/562 : ℚ), (1909/3456 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3417911917/2000000000000 : ℚ),(8544779793/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21673076657/1250000000000 : ℚ),(173384613257/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
            upperPowers := ![⟨(550780370267/10000000000000 : ℚ),(137695092567/2500000000000 : ℚ)⟩, ⟨(81402763061/400000000000 : ℚ),(1017534538263/5000000000000 : ℚ)⟩, ⟨(977481483893/5000000000000 : ℚ),(1954962967787/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-8741778944477/200000000000000 : ℚ)]
            slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (10774292673573/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19571963295598769/462554000000000000 : ℚ), (-26621959099931747/133190000000000000 : ℚ), (-411620589143161/2341000000000000 : ℚ)]
            pairSlope := ![(-4332524923953681/7227406250000000 : ℚ), (9727614541063503/13319000000000000 : ℚ), (145957080993039/182890625000000 : ℚ)]
            pairLower := ![(-271/390 : ℚ), (43/119 : ℚ), (1/4 : ℚ)]
            pairUpper := ![(-137/1904 : ℚ), (315/562 : ℚ), (3637/5184 : ℚ)]
            anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16069446589/625000000000 : ℚ),(10284445817/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(997619691997/10000000000000 : ℚ),(498809845999/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1871167435579/5000000000000 : ℚ),(3742334871159/10000000000000 : ℚ)⟩, ⟨(160076670619/2500000000000 : ℚ),(640306682477/10000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4102180697/5000000000000 : ℚ),(1640872279/2000000000000 : ℚ)⟩, ⟨(2094837999361/10000000000000 : ℚ),(1047418999681/5000000000000 : ℚ)⟩, ⟨(768141851311/2000000000000 : ℚ),(960177314139/2500000000000 : ℚ)⟩] }
          { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-3363618506763/80000000000000 : ℚ)]
            slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (4101809476171/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19263508530546613/462554000000000000 : ℚ), (-13184310567483723/66595000000000000 : ℚ), (-817291664662703/4682000000000000 : ℚ)]
            pairSlope := ![(-17021528925003057/28909625000000000 : ℚ), (5962742631915097/8324375000000000 : ℚ), (287734445495361/365781250000000 : ℚ)]
            pairLower := ![(-271/390 : ℚ), (43/119 : ℚ), (1/4 : ℚ)]
            pairUpper := ![(-137/1904 : ℚ), (315/562 : ℚ), (3637/5184 : ℚ)]
            anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(240258464767/10000000000000 : ℚ),(234627407/9765625000 : ℚ)⟩]
            anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(466114713201/5000000000000 : ℚ),(932229426403/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1837417654573/5000000000000 : ℚ),(3674835309147/10000000000000 : ℚ)⟩, ⟨(608532964341/10000000000000 : ℚ),(304266482171/5000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7192791369/10000000000000 : ℚ),(719279137/1000000000000 : ℚ)⟩, ⟨(81402763061/400000000000 : ℚ),(1017534538263/5000000000000 : ℚ)⟩, ⟨(3773247974001/10000000000000 : ℚ),(1886623987001/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (1/4 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-32737266024681/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (123712965321147/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-102113013445271/3530000000000000 : ℚ), (-32571972464160181/66595000000000000 : ℚ), (-3604421283677019/9770000000000000 : ℚ)]
            pairSlope := ![(-4377722984193/8825000000000 : ℚ), (10375266238076277/8324375000000000 : ℚ), (344558024945991/305312500000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (315/562 : ℚ), (1045/2592 : ℚ)]
            pairUpper := ![(-37/624 : ℚ), (229/324 : ℚ), (337/432 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96286076543/1000000000000 : ℚ),(962860765431/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28637260491/125000000000 : ℚ),(2290980839281/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(2094837999361/10000000000000 : ℚ),(1047418999681/5000000000000 : ℚ)⟩, ⟨(860596334087/10000000000000 : ℚ),(107574541761/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(4865710467/10000000000000 : ℚ),(1216427617/2500000000000 : ℚ)⟩, ⟨(3918179019189/10000000000000 : ℚ),(391817901919/1000000000000 : ℚ)⟩, ⟨(2557199555599/5000000000000 : ℚ),(5114399111199/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-12908287445211/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (9652753928191/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-99947230597659/3530000000000000 : ℚ), (-16387671123789999/33297500000000000 : ℚ), (-3615737192630563/9770000000000000 : ℚ)]
            pairSlope := ![(-106921719052083/220625000000000 : ℚ), (41327414661333573/33297500000000000 : ℚ), (342541197126063/305312500000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (315/562 : ℚ), (1045/2592 : ℚ)]
            pairUpper := ![(-37/624 : ℚ), (229/324 : ℚ), (337/432 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(922020531799/10000000000000 : ℚ),(4610102659/50000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274225963869/1250000000000 : ℚ),(2193807710953/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(81402763061/400000000000 : ℚ),(1017534538263/5000000000000 : ℚ)⟩, ⟨(164476384987/2000000000000 : ℚ),(102797740617/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(4224712109/10000000000000 : ℚ),(422471211/1000000000000 : ℚ)⟩, ⟨(1925390402709/5000000000000 : ℚ),(3850780805419/10000000000000 : ℚ)⟩, ⟨(2525642796579/5000000000000 : ℚ),(5051285593159/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-54580297764341/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (170682461590311/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(362984901145991/13810000000000000 : ℚ), (-32571972464160181/66595000000000000 : ℚ), (-3901854819076133/6242000000000000 : ℚ)]
            pairSlope := ![(-3630990238083/21578125000000 : ℚ), (10375266238076277/8324375000000000 : ℚ), (364825260730413/243828125000000 : ℚ)]
            pairLower := ![(-27/64 : ℚ), (315/562 : ℚ), (1909/3456 : ℚ)]
            pairUpper := ![(41/312 : ℚ), (229/324 : ℚ), (553/648 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80265143771/500000000000 : ℚ),(1605302875421/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1580393162873/5000000000000 : ℚ),(3160786325747/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(2094837999361/10000000000000 : ℚ),(1047418999681/5000000000000 : ℚ)⟩, ⟨(402769820117/2000000000000 : ℚ),(1006924550293/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(834312989/200000000000 : ℚ),(41715649451/10000000000000 : ℚ)⟩, ⟨(3918179019189/10000000000000 : ℚ),(391817901919/1000000000000 : ℚ)⟩, ⟨(3258932332579/5000000000000 : ℚ),(6517864665159/10000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-21725666648067/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (67221145813767/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(345271019987487/13810000000000000 : ℚ), (-16387671123789999/33297500000000000 : ℚ), (-19735584264935323/31210000000000000 : ℚ)]
            pairSlope := ![(-8716161438387/53945312500000 : ℚ), (41327414661333573/33297500000000000 : ℚ), (7308534725613/4876562500000 : ℚ)]
            pairLower := ![(-27/64 : ℚ), (315/562 : ℚ), (1909/3456 : ℚ)]
            pairUpper := ![(41/312 : ℚ), (229/324 : ℚ), (553/648 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1551833332003/10000000000000 : ℚ),(387958333001/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1527753313949/5000000000000 : ℚ),(3055506627899/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(81402763061/400000000000 : ℚ),(1017534538263/5000000000000 : ℚ)⟩, ⟨(977481483893/5000000000000 : ℚ),(1954962967787/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3769037621/1000000000000 : ℚ),(37690376211/10000000000000 : ℚ)⟩, ⟨(1925390402709/5000000000000 : ℚ),(3850780805419/10000000000000 : ℚ)⟩, ⟨(1616601039109/2500000000000 : ℚ),(6466404156437/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-11477340365411/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (63945073002321/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-65977603834271/3730000000000000 : ℚ), (-88429905794606087/241870000000000000 : ℚ), (-913162537634751/8090000000000000 : ℚ)]
            pairSlope := ![(-111451730429011/233125000000000 : ℚ), (63383185298229937/60467500000000000 : ℚ), (83439830488779/126406250000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (229/476 : ℚ), (3/16 : ℚ)]
            pairUpper := ![(-71/1904 : ℚ), (186/281 : ℚ), (1133/1728 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13502753371/400000000000 : ℚ),(84392208569/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1184168018561/10000000000000 : ℚ),(592084009281/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(278180567/2000000000000 : ℚ),(347725709/2500000000000 : ℚ)⟩, ⟨(1641148537161/5000000000000 : ℚ),(3282297074323/10000000000000 : ℚ)⟩, ⟨(3199283039309/10000000000000 : ℚ),(319928303931/1000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-4438516415981/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (24467154215559/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-193548133135237/11190000000000000 : ℚ), (-1106599345313869/3023375000000000 : ℚ), (-14084744620541/126406250000000 : ℚ)]
            pairSlope := ![(-326610644801917/699375000000000 : ℚ), (62807964549192177/60467500000000000 : ℚ), (654976092357/1011250000000 : ℚ)]
            pairLower := ![(-5/8 : ℚ), (229/476 : ℚ), (3/16 : ℚ)]
            pairUpper := ![(-71/1904 : ℚ), (186/281 : ℚ), (1133/1728 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(158518443427/5000000000000 : ℚ),(63407377371/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(556071686717/5000000000000 : ℚ),(222428674687/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1179984663/10000000000000 : ℚ),(147498083/1250000000000 : ℚ)⟩, ⟨(3215275689543/10000000000000 : ℚ),(401909461193/1250000000000 : ℚ)⟩, ⟨(1566235186919/5000000000000 : ℚ),(3132470373839/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-30881905648053/200000000000000 : ℚ)]
            slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (119250844266627/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2289634180410087/78897500000000000 : ℚ), (-88429905794606087/241870000000000000 : ℚ), (-6858378721870497/19690000000000000 : ℚ)]
            pairSlope := ![(-223992351428097/1972437500000000 : ℚ), (63383185298229937/60467500000000000 : ℚ), (336573460262313/307656250000000 : ℚ)]
            pairLower := ![(-181/480 : ℚ), (229/476 : ℚ), (25/64 : ℚ)]
            pairUpper := ![(167/952 : ℚ), (186/281 : ℚ), (1997/2592 : ℚ)]
            anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(227072835647/2500000000000 : ℚ),(908291342589/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22083489679/100000000000 : ℚ),(2208348967901/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(179605991353/2500000000000 : ℚ),(718423965413/10000000000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(90994409591/10000000000000 : ℚ),(11374301199/1250000000000 : ℚ)⟩, ⟨(1641148537161/5000000000000 : ℚ),(3282297074323/10000000000000 : ℚ)⟩, ⟨(618181915223/1250000000000 : ℚ),(989091064357/2000000000000 : ℚ)⟩] }
          { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-12163570705829/80000000000000 : ℚ)]
            slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (46472737656103/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(8652563872029257/315590000000000000 : ℚ), (-1106599345313869/3023375000000000 : ℚ), (-3436776911067011/9845000000000000 : ℚ)]
            pairSlope := ![(-6702906864003/61638671875000 : ℚ), (62807964549192177/60467500000000000 : ℚ), (83580729969177/76914062500000 : ℚ)]
            pairLower := ![(-181/480 : ℚ), (229/476 : ℚ), (25/64 : ℚ)]
            pairUpper := ![(167/952 : ℚ), (186/281 : ℚ), (1997/2592 : ℚ)]
            anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(434413239493/5000000000000 : ℚ),(868826478987/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1056198583093/5000000000000 : ℚ),(2112397166187/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(68423089211/1000000000000 : ℚ),(684230892111/10000000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(41705054391/5000000000000 : ℚ),(83410108783/10000000000000 : ℚ)⟩, ⟨(3215275689543/10000000000000 : ℚ),(401909461193/1250000000000 : ℚ)⟩, ⟨(4881389201729/10000000000000 : ℚ),(488138920173/1000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (1/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-80292949216593/200000000000000 : ℚ), (-17/10 : ℚ), (-278634867909/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (-217641123523467/200000000000000 : ℚ), (27/10 : ℚ), (-6152866759593/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-392093057274513/943281250000000 : ℚ), (-833968849231977/9674800000000000 : ℚ), (1651119494493087/34010000000000000 : ℚ)]
          pairSlope := ![(-1335374307274513/943281250000000 : ℚ), (5652967659564771/12093500000000000 : ℚ), (41457758071401/531406250000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (43/195 : ℚ), (-43/162 : ℚ)]
          pairUpper := ![(-2955/8992 : ℚ), (229/476 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2048785793/2500000000000 : ℚ),(8195143173/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(100759779409/250000000000 : ℚ),(4030391176361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113941977029/10000000000000 : ℚ),(11394197703/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5273772619/312500000000 : ℚ),(168760723809/10000000000000 : ℚ)⟩, ⟨(27840324359/1000000000000 : ℚ),(278403243591/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(495556531853/10000000000000 : ℚ),(247778265927/5000000000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-32189860416249/80000000000000 : ℚ), (-7/4 : ℚ), (-100583842097/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (-86330139935369/80000000000000 : ℚ), (11/4 : ℚ), (-439521441997/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-791722697764223/1886562500000000 : ℚ), (-20378169325779443/241870000000000000 : ℚ), (1565019875721637/34010000000000000 : ℚ)]
          pairSlope := ![(-2678285197764223/1886562500000000 : ℚ), (2739388761635253/6046750000000000 : ℚ), (1598639372793/21256250000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (43/195 : ℚ), (-43/162 : ℚ)]
          pairUpper := ![(-2955/8992 : ℚ), (229/476 : ℚ), (25/64 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1796140037/2500000000000 : ℚ),(7184560149/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3924097269789/10000000000000 : ℚ),(392409726979/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99891236817/10000000000000 : ℚ),(49945618409/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78237159767/5000000000000 : ℚ),(31294863907/2000000000000 : ℚ)⟩, ⟨(65134633159/2500000000000 : ℚ),(260538532637/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(58591993877/1250000000000 : ℚ),(468735951017/10000000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (-13/16 : ℚ)
        (.split 3 (1/8 : ℚ)
          (.cell
            { offset := ![(-260644502897461/200000000000000 : ℚ), (-178145003890361/200000000000000 : ℚ), (-17/10 : ℚ), (-23914725890117/200000000000000 : ℚ)]
              slope := ![(-456788743414569/200000000000000 : ℚ), (-359462346194691/200000000000000 : ℚ), (27/10 : ℚ), (-101519207002467/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-275838923681731/292343750000000 : ℚ), (0 : ℚ), (-63146362339/53400878906250 : ℚ)]
              pairSlope := ![(-568182673681731/292343750000000 : ℚ), (2850985298031/22900000000000 : ℚ), (-24422409464949/71201171875000 : ℚ)]
              pairLower := ![(-1 : ℚ), (0 : ℚ), (-43/81 : ℚ)]
              pairUpper := ![(-3313/5184 : ℚ), (229/780 : ℚ), (-143/41472 : ℚ)]
              anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(104791178759/200000000000 : ℚ),(5239558937951/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(175843572721/2500000000000 : ℚ),(140674858177/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1664177528679/2500000000000 : ℚ),(6656710114717/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93999265743/500000000000 : ℚ),(1879985314861/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(1809069614079/10000000000000 : ℚ),(353333909/1953125000 : ℚ)⟩]
              upperPowers := ![⟨(746349772587/2500000000000 : ℚ),(2985399090349/10000000000000 : ℚ)⟩, ⟨(91377733911/2500000000000 : ℚ),(73102187129/2000000000000 : ℚ)⟩, ⟨(449261/2000000000000 : ℚ),(1123153/5000000000000 : ℚ)⟩] }
            { offset := ![(-106797254831733/80000000000000 : ℚ), (-72481057300257/80000000000000 : ℚ), (-7/4 : ℚ), (-1874977771301/16000000000000 : ℚ)]
              slope := ![(-185185387688499/80000000000000 : ℚ), (-144705180685901/80000000000000 : ℚ), (11/4 : ℚ), (-39375740966969/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-281192138168833/292343750000000 : ℚ), (0 : ℚ), (-250597043759269/218730000000000000 : ℚ)]
              pairSlope := ![(-573535888168833/292343750000000 : ℚ), (1675953786663/14312500000000 : ℚ), (-47322512637453/142402343750000 : ℚ)]
              pairLower := ![(-1 : ℚ), (0 : ℚ), (-43/81 : ℚ)]
              pairUpper := ![(-3313/5184 : ℚ), (229/780 : ℚ), (-143/41472 : ℚ)]
              anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1294304594647/2500000000000 : ℚ),(5177218378589/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8370436479/125000000000 : ℚ),(669634918321/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(1315501642599/2000000000000 : ℚ),(1644377053249/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1789806407589/10000000000000 : ℚ),(178980640759/1000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(876343672517/5000000000000 : ℚ),(350537469007/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1459655011303/5000000000000 : ℚ),(2919310022607/10000000000000 : ℚ)⟩, ⟨(68757078427/2000000000000 : ℚ),(42973174017/1250000000000 : ℚ)⟩, ⟨(338359/2000000000000 : ℚ),(422949/2500000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-260644502897461/200000000000000 : ℚ), (-67291016087007/200000000000000 : ℚ), (-17/10 : ℚ), (-7148091448751/200000000000000 : ℚ)]
              slope := ![(-456788743414569/200000000000000 : ℚ), (-38946242678931/40000000000000 : ℚ), (27/10 : ℚ), (-47459485212093/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-121294464995883321/256345000000000000 : ℚ), (0 : ℚ), (119846444085201/6213125000000000 : ℚ)]
              pairSlope := ![(-20649246988646961/16021562500000000 : ℚ), (2850985298031/22900000000000 : ℚ), (-497861002287/4854003906250 : ℚ)]
              pairLower := ![(-919/1124 : ℚ), (0 : ℚ), (-55/162 : ℚ)]
              pairUpper := ![(-1207/2592 : ℚ), (229/780 : ℚ), (967/6912 : ℚ)]
              anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1979147531969/10000000000000 : ℚ),(197914753197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42047596757/2000000000000 : ℚ),(105118991893/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1803066790691/5000000000000 : ℚ),(3606133581383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(878879355779/10000000000000 : ℚ),(43943967789/500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(5806077658829/10000000000000 : ℚ),(580607765883/1000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(21644557607/400000000000 : ℚ),(33819621261/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(39686715557/312500000000 : ℚ),(50798995913/400000000000 : ℚ)⟩, ⟨(91377733911/2500000000000 : ℚ),(73102187129/2000000000000 : ℚ)⟩, ⟨(9879874003/2000000000000 : ℚ),(1543730313/312500000000 : ℚ)⟩] }
            { offset := ![(-106797254831733/80000000000000 : ℚ), (-26889208750219/80000000000000 : ℚ), (-7/4 : ℚ), (-2740175093947/80000000000000 : ℚ)]
              slope := ![(-185185387688499/80000000000000 : ℚ), (-76990352659451/80000000000000 : ℚ), (11/4 : ℚ), (-18000768229433/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-9543543041284123/20026953125000000 : ℚ), (0 : ℚ), (450607915422601/24852500000000000 : ℚ)]
              pairSlope := ![(-51503085291641751/40053906250000000 : ℚ), (1675953786663/14312500000000 : ℚ), (-37899037417149/388320312500000 : ℚ)]
              pairLower := ![(-919/1124 : ℚ), (0 : ℚ), (-55/162 : ℚ)]
              pairUpper := ![(-1207/2592 : ℚ), (229/780 : ℚ), (967/6912 : ℚ)]
              anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(1920657767871/10000000000000 : ℚ),(30010277623/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195726792423/10000000000000 : ℚ),(24465849053/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(87489037113/250000000000 : ℚ),(3499561484521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(818216737701/10000000000000 : ℚ),(409108368851/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(5747914513551/10000000000000 : ℚ),(359244657097/625000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(512661974803/10000000000000 : ℚ),(128165493701/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(1222358932369/10000000000000 : ℚ),(122235893237/1000000000000 : ℚ)⟩, ⟨(68757078427/2000000000000 : ℚ),(42973174017/1250000000000 : ℚ)⟩, ⟨(22386311987/5000000000000 : ℚ),(1790904959/400000000000 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-10686936383851/40000000000000 : ℚ), (-17/10 : ℚ), (-3225498114937/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (-168417930426651/200000000000000 : ℚ), (27/10 : ℚ), (-28755918026109/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1861729236349901/6460000000000000 : ℚ), (-6755989369019/327500000000000 : ℚ), (161401278590171/3993125000000000 : ℚ)]
            pairSlope := ![(-426879193418433/403750000000000 : ℚ), (1947984155727/8187500000000 : ℚ), (-9490549328541/99828125000000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (3/32 : ℚ), (-251/648 : ℚ)]
            pairUpper := ![(-407/1296 : ℚ), (11/30 : ℚ), (791/3456 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1571608291741/10000000000000 : ℚ),(785804145871/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47433795807/5000000000000 : ℚ),(18973518323/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(24366020027/78125000000 : ℚ),(3118850563457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(532517000483/10000000000000 : ℚ),(133129250121/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(772443160543/10000000000000 : ℚ),(24138848767/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(219200431687/5000000000000 : ℚ),(3507206907/80000000000 : ℚ)⟩, ⟨(666089921067/10000000000000 : ℚ),(166522480267/2500000000000 : ℚ)⟩, ⟨(93303391119/5000000000000 : ℚ),(186606782239/10000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-4252260185171/16000000000000 : ℚ), (-7/4 : ℚ), (-1218386647839/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (-66303237438713/80000000000000 : ℚ), (11/4 : ℚ), (-10747201159761/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1153998427401/4000000000000 : ℚ), (-2588668904257/131000000000000 : ℚ), (305532412982923/7986250000000000 : ℚ)]
            pairSlope := ![(-1313007907851/1250000000000 : ℚ), (927913240851/4093750000000 : ℚ), (-1140730954281/12478515625000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (3/32 : ℚ), (-251/648 : ℚ)]
            pairUpper := ![(-407/1296 : ℚ), (11/30 : ℚ), (791/3456 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(303732870369/2000000000000 : ℚ),(759332175923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87027617701/10000000000000 : ℚ),(43513808851/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3013783519941/10000000000000 : ℚ),(1506891759971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3908073149/80000000000 : ℚ),(244254571813/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(147333485643/2000000000000 : ℚ),(92083428527/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(82746735059/2000000000000 : ℚ),(12929177353/312500000000 : ℚ)⟩, ⟨(633499729393/10000000000000 : ℚ),(316749864697/5000000000000 : ℚ)⟩, ⟨(6933740007/400000000000 : ℚ),(10833968761/625000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-2021992985273/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (21430265484339/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-277356221405857/27110000000000000 : ℚ), (-85428061928033/380000000000000 : ℚ), (66609496292787/7250000000000000 : ℚ)]
          pairSlope := ![(-789824396386103/1694375000000000 : ℚ), (30201676071441/38000000000000 : ℚ), (73384773503589/226562500000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (11/30 : ℚ), (-73/2592 : ℚ)]
          pairUpper := ![(-99/4496 : ℚ), (143/238 : ℚ), (17/32 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29735190959/5000000000000 : ℚ),(59470381919/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99214192057/2500000000000 : ℚ),(396856768229/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(666089921067/10000000000000 : ℚ),(166522480267/2500000000000 : ℚ)⟩, ⟨(651864349/10000000000000 : ℚ),(13037287/200000000000 : ℚ)⟩]
          upperPowers := ![⟨(335416179/10000000000000 : ℚ),(16770809/500000000000 : ℚ)⟩, ⟨(2527257634153/10000000000000 : ℚ),(1263628817077/5000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-757202623559/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (7940353164447/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-271056109275313/27110000000000000 : ℚ), (-84823807440967/380000000000000 : ℚ), (128952933897067/14500000000000000 : ℚ)]
          pairSlope := ![(-771493956919519/1694375000000000 : ℚ), (326690391473817/418000000000000 : ℚ), (142207414482699/453125000000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (11/30 : ℚ), (-73/2592 : ℚ)]
          pairUpper := ![(-99/4496 : ℚ), (143/238 : ℚ), (17/32 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54085901681/10000000000000 : ℚ),(27042950841/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180462571919/5000000000000 : ℚ),(360925143839/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(633499729393/10000000000000 : ℚ),(316749864697/5000000000000 : ℚ)⟩, ⟨(545307691/10000000000000 : ℚ),(136326923/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(277156107/10000000000000 : ℚ),(69289027/2500000000000 : ℚ)⟩, ⟨(492739600191/2000000000000 : ℚ),(615924500239/2500000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-8749830432083/200000000000000 : ℚ), (-17/10 : ℚ), (-3787332617/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (-53902698704343/200000000000000 : ℚ), (27/10 : ℚ), (82181980863/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-9828914649253/1990000000000000 : ℚ), (-78969723656697/1015000000000000 : ℚ), (316314663046277/6746000000000000 : ℚ)]
          pairSlope := ![(-56923749478521/124375000000000 : ℚ), (60016664527131/126875000000000 : ℚ), (2675074338801/26351562500000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (3/16 : ℚ), (-79/324 : ℚ)]
          pairUpper := ![(-7/648 : ℚ), (20/39 : ℚ), (703/1728 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55696067/5000000000000 : ℚ),(22278427/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(499099062077/5000000000000 : ℚ),(199639624831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(475590167/625000000000 : ℚ),(7609442673/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(55342863671/2500000000000 : ℚ),(44274290937/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(24517839/5000000000000 : ℚ),(49035679/10000000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(55117727319/625000000000 : ℚ),(176376727421/2000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-3366773915859/80000000000000 : ℚ), (-7/4 : ℚ), (-1262576361/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (-20521288629919/80000000000000 : ℚ), (11/4 : ℚ), (135534736007/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-19204814840529/3980000000000000 : ℚ), (-7720328949391/101500000000000 : ℚ), (1500748361171527/33730000000000000 : ℚ)]
          pairSlope := ![(-222407220219903/497500000000000 : ℚ), (3640454790219/7929687500000 : ℚ), (6447767584059/65878906250000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (3/16 : ℚ), (-79/324 : ℚ)]
          pairUpper := ![(-7/648 : ℚ), (20/39 : ℚ), (703/1728 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11273003/1250000000000 : ℚ),(3607361/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(466392923407/5000000000000 : ℚ),(186557169363/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3080334909/5000000000000 : ℚ),(6160669819/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(103144417441/5000000000000 : ℚ),(206288834883/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39101043/10000000000000 : ℚ),(9775261/2500000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(421552693197/5000000000000 : ℚ),(168621077279/2000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-1459567171677/200000000000000 : ℚ), (-17/10 : ℚ), (-312651171657/200000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (-3490840238859/40000000000000 : ℚ), (27/10 : ℚ), (6615679839993/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-77392824597643/50630000000000000 : ℚ), (0 : ℚ), (171432520086789/3205000000000000 : ℚ)]
        pairSlope := ![(-62695017939393/126575000000000 : ℚ), (8251520742003/28625000000000 : ℚ), (16131684712509/50078125000000 : ℚ)]
        pairLower := ![(-157/238 : ℚ), (0 : ℚ), (-4/27 : ℚ)]
        pairUpper := ![(-1/324 : ℚ), (229/476 : ℚ), (19/32 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4597811347/5000000000000 : ℚ),(1839124539/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122512589629/10000000000000 : ℚ),(12251258963/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1626077654469/5000000000000 : ℚ),(3252155308939/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(57660687113/10000000000000 : ℚ),(28830343557/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(832719/5000000000000 : ℚ),(1665439/10000000000000 : ℚ)⟩, ⟨(1386810208739/10000000000000 : ℚ),(69340510437/500000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-543294305397/80000000000000 : ℚ), (-7/4 : ℚ), (-113104321901/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (-6428221697293/80000000000000 : ℚ), (11/4 : ℚ), (2367954874681/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-379007689381021/253150000000000000 : ℚ), (0 : ℚ), (332111238946741/6410000000000000 : ℚ)]
        pairSlope := ![(-30702180627667521/63287500000000000 : ℚ), (159101918980319/572500000000000 : ℚ), (62968301643321/200312500000000 : ℚ)]
        pairLower := ![(-157/238 : ℚ), (0 : ℚ), (-4/27 : ℚ)]
        pairUpper := ![(-1/324 : ℚ), (229/476 : ℚ), (19/32 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4039440067/5000000000000 : ℚ),(1615776027/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21526862497/2000000000000 : ℚ),(53817156243/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1592602585913/5000000000000 : ℚ),(3185205171827/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(13102514029/2500000000000 : ℚ),(52410056117/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1247387/10000000000000 : ℚ),(311847/2500000000000 : ℚ)⟩, ⟨(6684954579/50000000000 : ℚ),(1336990915801/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩] }
    )
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-14992108189741/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (75658482790047/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(180290570002626859/5932750000000000000 : ℚ), (-85428061928033/380000000000000 : ℚ), (-608195137879213/3962500000000000 : ℚ)]
          pairSlope := ![(-7360563558275851/92699218750000000 : ℚ), (30201676071441/38000000000000 : ℚ), (93136424951799/123828125000000 : ℚ)]
          pairLower := ![(-1327/3808 : ℚ), (11/30 : ℚ), (791/3456 : ℚ)]
          pairUpper := ![(463/2248 : ℚ), (143/238 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11023608963/250000000000 : ℚ),(440944358521/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140108301463/1000000000000 : ℚ),(1401083014631/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(290295135809/5000000000000 : ℚ),(580590271619/10000000000000 : ℚ)⟩, ⟨(666089921067/10000000000000 : ℚ),(166522480267/2500000000000 : ℚ)⟩, ⟨(93303391119/5000000000000 : ℚ),(186606782239/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(701760067/50000000000 : ℚ),(140352013401/10000000000000 : ℚ)⟩, ⟨(2527257634153/10000000000000 : ℚ),(1263628817077/5000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-5826500960389/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (29092600622217/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(530453919290209/18539843750000000 : ℚ), (-84823807440967/380000000000000 : ℚ), (-482182367532943/3170000000000000 : ℚ)]
          pairSlope := ![(-704041350028177/9269921875000000 : ℚ), (326690391473817/418000000000000 : ℚ), (3666895307559/4953125000000 : ℚ)]
          pairLower := ![(-1327/3808 : ℚ), (11/30 : ℚ), (791/3456 : ℚ)]
          pairUpper := ![(463/2248 : ℚ), (143/238 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(208089320013/5000000000000 : ℚ),(416178640027/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1322390937373/10000000000000 : ℚ),(661195468687/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(550780370267/10000000000000 : ℚ),(137695092567/2500000000000 : ℚ)⟩, ⟨(633499729393/10000000000000 : ℚ),(316749864697/5000000000000 : ℚ)⟩, ⟨(6933740007/400000000000 : ℚ),(10833968761/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(129690415407/10000000000000 : ℚ),(8105650963/625000000000 : ℚ)⟩, ⟨(492739600191/2000000000000 : ℚ),(615924500239/2500000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-707390218467/200000000000000 : ℚ), (-17/10 : ℚ), (-5572320832827/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (11062174637277/200000000000000 : ℚ), (27/10 : ℚ), (40571967478023/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(63424220329588659/2028535000000000000 : ℚ), (-78969723656697/1015000000000000 : ℚ), (-436457343912661/13930000000000000 : ℚ)]
          pairSlope := ![(-1764031303885743/31695859375000000 : ℚ), (60016664527131/126875000000000 : ℚ), (207589604662989/435312500000000 : ℚ)]
          pairLower := ![(-2955/8992 : ℚ), (3/16 : ℚ), (29/432 : ℚ)]
          pairUpper := ![(37/162 : ℚ), (20/39 : ℚ), (1567/2592 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163891789199/10000000000000 : ℚ),(409729473/25000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1638840687/80000000000 : ℚ),(51213771469/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(375666365537/5000000000000 : ℚ),(30053309243/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(495556531853/10000000000000 : ℚ),(247778265927/5000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(425156179/625000000000 : ℚ),(1360499773/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(185547076401/10000000000000 : ℚ),(92773538201/5000000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(2569637124333/10000000000000 : ℚ),(1284818562167/5000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-259803404613/80000000000000 : ℚ), (-7/4 : ℚ), (-2126285005149/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (803963063013/16000000000000 : ℚ), (11/4 : ℚ), (15317617980291/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(119225828028706039/4057070000000000000 : ℚ), (-7720328949391/101500000000000 : ℚ), (-53336677400743/1741250000000000 : ℚ)]
          pairSlope := ![(-1686561725431809/31695859375000000 : ℚ), (3640454790219/7929687500000 : ℚ), (202487049067869/435312500000000 : ℚ)]
          pairLower := ![(-2955/8992 : ℚ), (3/16 : ℚ), (29/432 : ℚ)]
          pairUpper := ![(37/162 : ℚ), (20/39 : ℚ), (1567/2592 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75938750183/5000000000000 : ℚ),(151877500367/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(182718877957/10000000000000 : ℚ),(91359438979/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34812768137/500000000000 : ℚ),(696255362741/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(58591993877/1250000000000 : ℚ),(468735951017/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(5943115773/10000000000000 : ℚ),(2971557887/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8617046877/500000000000 : ℚ),(172340937541/10000000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(1252891613861/5000000000000 : ℚ),(2505783227723/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/2 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/2 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 2 (1/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (1/8 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-262099851297/200000000000000 : ℚ), (-17/10 : ℚ), (-75067301152223/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (236814924429/8000000000000 : ℚ), (27/10 : ℚ), (208611872281053/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(393170382029267/15865000000000000 : ℚ), (-173211223645812671/241870000000000000 : ℚ), (-42452750664661/70625000000000 : ℚ)]
          pairSlope := ![(27247585989/6197265625000 : ℚ), (23851021565212407/15116875000000000 : ℚ), (51665887706067/35312500000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (186/281 : ℚ), (701/1296 : ℚ)]
          pairUpper := ![(1613/6240 : ℚ), (515/648 : ℚ), (731/864 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2207861798593/10000000000000 : ℚ),(1103930899297/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(109636539087/10000000000000 : ℚ),(6852283693/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3863182820019/10000000000000 : ℚ),(193159141001/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1641148537161/5000000000000 : ℚ),(3282297074323/10000000000000 : ℚ)⟩, ⟨(15222820673/80000000000 : ℚ),(951426292063/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(259187707149/10000000000000 : ℚ),(5183754143/200000000000 : ℚ)⟩, ⟨(336129802181/625000000000 : ℚ),(5378076834897/10000000000000 : ℚ)⟩, ⟨(3183902921337/5000000000000 : ℚ),(254712233707/400000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-94507770977/80000000000000 : ℚ), (-7/4 : ℚ), (-30057389007657/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (422434734953/16000000000000 : ℚ), (11/4 : ℚ), (82645511723599/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(734312607631813/31730000000000000 : ℚ), (-21938421276369289/30233750000000000 : ℚ), (-4806672388281107/7910000000000000 : ℚ)]
          pairSlope := ![(207325249443/49578125000000 : ℚ), (4782953183549823/3023375000000000 : ℚ), (362032093841049/247187500000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (186/281 : ℚ), (701/1296 : ℚ)]
          pairUpper := ![(1613/6240 : ℚ), (515/648 : ℚ), (731/864 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(268369544711/1250000000000 : ℚ),(2146956357689/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(96007894307/10000000000000 : ℚ),(24001973577/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1878307084627/5000000000000 : ℚ),(751322833851/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(3215275689543/10000000000000 : ℚ),(401909461193/1250000000000 : ℚ)⟩, ⟨(11532960711/62500000000 : ℚ),(1845273713761/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(60558749317/2500000000000 : ℚ),(242234997269/10000000000000 : ℚ)⟩, ⟨(5316656640973/10000000000000 : ℚ),(2658328320487/5000000000000 : ℚ)⟩, ⟨(6314805736489/10000000000000 : ℚ),(631480573649/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-17880383488231/200000000000000 : ℚ), (-17/10 : ℚ), (-100297928210537/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (84534343823727/200000000000000 : ℚ), (27/10 : ℚ), (250364266478937/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(507648055671359/30310000000000000 : ℚ), (-173211223645812671/241870000000000000 : ℚ), (-1049058210073197/1253000000000000 : ℚ)]
          pairSlope := ![(15228094341681/94718750000000 : ℚ), (23851021565212407/15116875000000000 : ℚ), (1727628690303/978906250000 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (186/281 : ℚ), (1133/1728 : ℚ)]
          pairUpper := ![(1223/3120 : ℚ), (515/648 : ℚ), (1163/1296 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1474969532507/5000000000000 : ℚ),(589987813003/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(31309016231/200000000000 : ℚ),(1565450811551/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(927275061033/2000000000000 : ℚ),(2318187652583/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(1641148537161/5000000000000 : ℚ),(3282297074323/10000000000000 : ℚ)⟩, ⟨(3199283039309/10000000000000 : ℚ),(319928303931/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(199422446029/2500000000000 : ℚ),(797689784117/10000000000000 : ℚ)⟩, ⟨(336129802181/625000000000 : ℚ),(5378076834897/10000000000000 : ℚ)⟩, ⟨(7465032891909/10000000000000 : ℚ),(746503289191/1000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-6971702910813/80000000000000 : ℚ), (-7/4 : ℚ), (-40375954644183/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (6522363919203/16000000000000 : ℚ), (11/4 : ℚ), (99720164867279/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6021549513269/378875000000000 : ℚ), (-21938421276369289/30233750000000000 : ℚ), (-10664393242812929/12530000000000000 : ℚ)]
          pairSlope := ![(909561742947/5919921875000 : ℚ), (4782953183549823/3023375000000000 : ℚ), (86918186843181/48945312500000 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (186/281 : ℚ), (1133/1728 : ℚ)]
          pairUpper := ![(1223/3120 : ℚ), (515/648 : ℚ), (1163/1296 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2883996760297/10000000000000 : ℚ),(1441998380149/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(741177718091/5000000000000 : ℚ),(1482355436183/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2266367383347/5000000000000 : ℚ),(906546953339/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(3215275689543/10000000000000 : ℚ),(401909461193/1250000000000 : ℚ)⟩, ⟨(1566235186919/5000000000000 : ℚ),(3132470373839/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(152239594659/2000000000000 : ℚ),(47574873331/625000000000 : ℚ)⟩, ⟨(5316656640973/10000000000000 : ℚ),(2658328320487/5000000000000 : ℚ)⟩, ⟨(3712363257121/5000000000000 : ℚ),(7424726514243/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-262099851297/200000000000000 : ℚ), (-17/10 : ℚ), (-44674449135893/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (236814924429/8000000000000 : ℚ), (27/10 : ℚ), (150461640844713/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(38249940953671/1425000000000000 : ℚ), (-2981076943373/5000000000000 : ℚ), (-4298314905080427/13270000000000000 : ℚ)]
          pairSlope := ![(1125391069339/89062500000000 : ℚ), (10102399709871/7150000000000 : ℚ), (21822954098157/20734375000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (143/238 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(149/544 : ℚ), (429/562 : ℚ), (2623/3456 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(328488596587/2500000000000 : ℚ),(1313954386349/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(109636539087/10000000000000 : ℚ),(6852283693/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2786326682309/10000000000000 : ℚ),(278632668231/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2527257634153/10000000000000 : ℚ),(1263628817077/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(37878773523/1250000000000 : ℚ),(60606037637/2000000000000 : ℚ)⟩, ⟨(4823326230553/10000000000000 : ℚ),(2411663115277/5000000000000 : ℚ)⟩, ⟨(4749045202493/10000000000000 : ℚ),(2374522601247/5000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-94507770977/80000000000000 : ℚ), (-7/4 : ℚ), (-17716818557841/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (422434734953/16000000000000 : ℚ), (11/4 : ℚ), (59038066710051/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(954037772071/38000000000000 : ℚ), (-228818572568471/380000000000000 : ℚ), (-8605743713063/26540000000000 : ℚ)]
          pairSlope := ![(35733896691/2968750000000 : ℚ), (38370252495971081/27170000000000000 : ℚ), (5413664225637/5183593750000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (143/238 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(149/544 : ℚ), (429/562 : ℚ), (2623/3456 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(316371759961/2500000000000 : ℚ),(253097407969/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(96007894307/10000000000000 : ℚ),(24001973577/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134177424341/500000000000 : ℚ),(2683548486821/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(492739600191/2000000000000 : ℚ),(615924500239/2500000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(28403068681/1000000000000 : ℚ),(284030686811/10000000000000 : ℚ)⟩, ⟨(4758638190313/10000000000000 : ℚ),(2379319095157/5000000000000 : ℚ)⟩, ⟨(4684006953879/10000000000000 : ℚ),(117100173847/250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-17880383488231/200000000000000 : ℚ), (-17/10 : ℚ), (-72735464953381/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (84534343823727/200000000000000 : ℚ), (27/10 : ℚ), (204507956632077/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(637281210699933/51140000000000000 : ℚ), (-2981076943373/5000000000000 : ℚ), (-4637465556135003/7985000000000000 : ℚ)]
          pairSlope := ![(645500560197207/3196250000000000 : ℚ), (10102399709871/7150000000000 : ℚ), (357931993420863/249531250000000 : ℚ)]
          pairLower := ![(-37/624 : ℚ), (143/238 : ℚ), (17/32 : ℚ)]
          pairUpper := ![(115/272 : ℚ), (429/562 : ℚ), (4351/5184 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106963919049/500000000000 : ℚ),(2139278380981/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(31309016231/200000000000 : ℚ),(1565450811551/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151487375283/400000000000 : ℚ),(946796095519/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4865710467/10000000000000 : ℚ),(1216427617/2500000000000 : ℚ)⟩, ⟨(2527257634153/10000000000000 : ℚ),(1263628817077/5000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(244617845489/2500000000000 : ℚ),(978471381957/10000000000000 : ℚ)⟩, ⟨(4823326230553/10000000000000 : ℚ),(2411663115277/5000000000000 : ℚ)⟩, ⟨(623153507951/1000000000000 : ℚ),(6231535079511/10000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-6971702910813/80000000000000 : ℚ), (-7/4 : ℚ), (-29106694032077/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (6522363919203/16000000000000 : ℚ), (11/4 : ℚ), (80972336837183/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(60847689711679/5114000000000000 : ℚ), (-228818572568471/380000000000000 : ℚ), (-9370799446704767/15970000000000000 : ℚ)]
          pairSlope := ![(494875612023/2557000000000 : ℚ), (38370252495971081/27170000000000000 : ℚ), (358101138518181/249531250000000 : ℚ)]
          pairLower := ![(-37/624 : ℚ), (143/238 : ℚ), (17/32 : ℚ)]
          pairUpper := ![(115/272 : ℚ), (429/562 : ℚ), (4351/5184 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1039524786859/5000000000000 : ℚ),(2079049573719/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(741177718091/5000000000000 : ℚ),(1482355436183/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1840280382663/5000000000000 : ℚ),(3680560765327/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4224712109/10000000000000 : ℚ),(422471211/1000000000000 : ℚ)⟩, ⟨(492739600191/2000000000000 : ℚ),(615924500239/2500000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(937248113359/10000000000000 : ℚ),(11715601417/125000000000 : ℚ)⟩, ⟨(4758638190313/10000000000000 : ℚ),(2379319095157/5000000000000 : ℚ)⟩, ⟨(6177194110171/10000000000000 : ℚ),(1544298527543/2500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (1/4 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 1 (1/4 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 1 (1/8 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-131453483103941/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (296852915211561/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-29914629008213/876250000000000 : ℚ), (-440558344894490607/459230000000000000 : ℚ), (-145741678553837/153750000000000 : ℚ)]
            pairSlope := ![(33108262441167/109531250000000 : ℚ), (5411401317033723/2870187500000000 : ℚ), (753349993911/400390625000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (472/605 : ℚ), (1273/1728 : ℚ)]
            pairUpper := ![(9085/22208 : ℚ), (1087/1296 : ℚ), (1519/1728 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193313945741/500000000000 : ℚ),(3866278914821/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5497276207621/10000000000000 : ℚ),(2748638103811/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2557843029757/5000000000000 : ℚ),(1023137211903/2000000000000 : ℚ)⟩, ⟨(4381961897111/10000000000000 : ℚ),(547745237139/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(44758117089/500000000000 : ℚ),(895162341781/10000000000000 : ℚ)⟩, ⟨(19437315613/31250000000 : ℚ),(6219940996161/10000000000000 : ℚ)⟩, ⟨(7060539653239/10000000000000 : ℚ),(176513491331/250000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-10636738770579/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (118830389419181/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2077939254456079/63090000000000000 : ℚ), (-112187430109223249/114807500000000000 : ℚ), (-593762325809603/615000000000000 : ℚ)]
            pairSlope := ![(71411694821699/246445312500000 : ℚ), (10907614232510589/5740375000000000 : ℚ), (12148467530229/6406250000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (472/605 : ℚ), (1273/1728 : ℚ)]
            pairUpper := ![(9085/22208 : ℚ), (1087/1296 : ℚ), (1519/1728 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(759767055041/2000000000000 : ℚ),(1899417637603/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1080276267447/2000000000000 : ℚ),(1350345334309/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(5052580201363/10000000000000 : ℚ),(1263145050341/2500000000000 : ℚ)⟩, ⟨(1078879246027/2500000000000 : ℚ),(4315516984109/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(26751158809/312500000000 : ℚ),(856037081889/10000000000000 : ℚ)⟩, ⟨(770686062469/1250000000000 : ℚ),(6165488499753/10000000000000 : ℚ)⟩, ⟨(701517643527/1000000000000 : ℚ),(7015176435271/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-153939272716719/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (327883557593907/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-75295305521429/753125000000000 : ℚ), (-440558344894490607/459230000000000000 : ℚ), (-27362615195854741/24230000000000000 : ℚ)]
            pairSlope := ![(481489587048673/941406250000000 : ℚ), (5411401317033723/2870187500000000 : ℚ), (99151580011023/47324218750000 : ℚ)]
            pairLower := ![(15/64 : ℚ), (472/605 : ℚ), (1849/2304 : ℚ)]
            pairUpper := ![(5615/11104 : ℚ), (1087/1296 : ℚ), (2383/2592 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4527625668137/10000000000000 : ℚ),(2263812834069/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(303595886661/500000000000 : ℚ),(6071917733221/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19895757079/1000000000000 : ℚ),(198957570791/10000000000000 : ℚ)⟩, ⟨(2557843029757/5000000000000 : ℚ),(1023137211903/2000000000000 : ℚ)⟩, ⟨(2760558676527/5000000000000 : ℚ),(1104223470611/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1586535631449/10000000000000 : ℚ),(31730712629/200000000000 : ℚ)⟩, ⟨(19437315613/31250000000 : ℚ),(6219940996161/10000000000000 : ℚ)⟩, ⟨(398465225691/500000000000 : ℚ),(7969304513821/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-62463423124029/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (131636337762391/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-236126842118671/2410000000000000 : ℚ), (-112187430109223249/114807500000000000 : ℚ), (-13978898335584203/12115000000000000 : ℚ)]
            pairSlope := ![(18714699855323/37656250000000 : ℚ), (10907614232510589/5740375000000000 : ℚ), (40097569922721/18929687500000 : ℚ)]
            pairLower := ![(15/64 : ℚ), (472/605 : ℚ), (1849/2304 : ℚ)]
            pairUpper := ![(5615/11104 : ℚ), (1087/1296 : ℚ), (2383/2592 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2230836540143/5000000000000 : ℚ),(4461673080287/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(598346989829/1000000000000 : ℚ),(5983469898291/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(185035915813/10000000000000 : ℚ),(92517957907/5000000000000 : ℚ)⟩, ⟨(5052580201363/10000000000000 : ℚ),(1263145050341/2500000000000 : ℚ)⟩, ⟨(682589672439/1250000000000 : ℚ),(5460717379513/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(766678615519/5000000000000 : ℚ),(1533357231039/10000000000000 : ℚ)⟩, ⟨(770686062469/1250000000000 : ℚ),(6165488499753/10000000000000 : ℚ)⟩, ⟨(7935876016717/10000000000000 : ℚ),(3967938008359/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-113724380601033/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (270972959800563/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-80277279634247/2280625000000000 : ℚ), (-1389993429004007/1520000000000000 : ℚ), (-27752988693478061/34465000000000000 : ℚ)]
            pairSlope := ![(2214734565693/7126953125000 : ℚ), (3615770081876051/1976000000000000 : ℚ), (229397632056279/134628906250000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (429/562 : ℚ), (1759/2592 : ℚ)]
            pairUpper := ![(5209/12480 : ℚ), (91/110 : ℚ), (3893/4608 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1672417361779/5000000000000 : ℚ),(3344834723559/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1254504443521/2500000000000 : ℚ),(1003603554817/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(4823326230553/10000000000000 : ℚ),(2411663115277/5000000000000 : ℚ)⟩, ⟨(3510777239117/10000000000000 : ℚ),(1755388619559/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(945055653823/10000000000000 : ℚ),(14766494591/156250000000 : ℚ)⟩, ⟨(2996549896557/5000000000000 : ℚ),(1198619958623/2000000000000 : ℚ)⟩, ⟨(1585711692669/2500000000000 : ℚ),(6342846770677/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-45887544867567/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (108180005575213/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1240163589848131/36490000000000000 : ℚ), (-707296166698591/760000000000000 : ℚ), (-3523046855704187/4308125000000000 : ℚ)]
            pairSlope := ![(4250075551683/14253906250000 : ℚ), (1820458788088787/988000000000000 : ℚ), (230543661403863/134628906250000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (429/562 : ℚ), (1759/2592 : ℚ)]
            pairUpper := ![(5209/12480 : ℚ), (91/110 : ℚ), (3893/4608 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3277681776253/10000000000000 : ℚ),(1638840888127/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4917272980691/10000000000000 : ℚ),(1229318245173/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(4758638190313/10000000000000 : ℚ),(2379319095157/5000000000000 : ℚ)⟩, ⟨(3443378918239/10000000000000 : ℚ),(21521118239/62500000000 : ℚ)⟩]
            upperPowers := ![⟨(226164471449/2500000000000 : ℚ),(904657885797/10000000000000 : ℚ)⟩, ⟨(5936547467627/10000000000000 : ℚ),(1484136866907/2500000000000 : ℚ)⟩, ⟨(3144798480131/5000000000000 : ℚ),(6289596960263/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-139744249772091/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (308507300082207/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-667454296823269893/5940380000000000000 : ℚ), (-1389993429004007/1520000000000000 : ℚ), (-2408801336684039/2377500000000000 : ℚ)]
            pairSlope := ![(20293529562850791/37127375000000000 : ℚ), (3615770081876051/1976000000000000 : ℚ), (971131727097/495312500000 : ℚ)]
            pairLower := ![(2753/11104 : ℚ), (429/562 : ℚ), (2623/3456 : ℚ)]
            pairUpper := ![(3259/6240 : ℚ), (91/110 : ℚ), (6197/6912 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(822024998659/2000000000000 : ℚ),(256882812081/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(571309814967/1000000000000 : ℚ),(5713098149671/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(231569974253/10000000000000 : ℚ),(115784987127/5000000000000 : ℚ)⟩, ⟨(4823326230553/10000000000000 : ℚ),(2411663115277/5000000000000 : ℚ)⟩, ⟨(4749045202493/10000000000000 : ℚ),(2374522601247/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2704888747/15625000000 : ℚ),(1731128798081/10000000000000 : ℚ)⟩, ⟨(2996549896557/5000000000000 : ℚ),(1198619958623/2000000000000 : ℚ)⟩, ⟨(3723316666659/5000000000000 : ℚ),(7446633333319/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-11320411868323/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (123635597847267/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-655395074236311181/5940380000000000000 : ℚ), (-707296166698591/760000000000000 : ℚ), (-4912772842853033/4755000000000000 : ℚ)]
            pairSlope := ![(19755958709091813/37127375000000000 : ℚ), (1820458788088787/988000000000000 : ℚ), (24498727924059/12382812500000 : ℚ)]
            pairLower := ![(2753/11104 : ℚ), (429/562 : ℚ), (2623/3456 : ℚ)]
            pairUpper := ![(3259/6240 : ℚ), (91/110 : ℚ), (6197/6912 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(808600847737/2000000000000 : ℚ),(2021502119343/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1404949975537/2500000000000 : ℚ),(5619799902149/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(53993141133/2500000000000 : ℚ),(215972564533/10000000000000 : ℚ)⟩, ⟨(4758638190313/10000000000000 : ℚ),(2379319095157/5000000000000 : ℚ)⟩, ⟨(4684006953879/10000000000000 : ℚ),(117100173847/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1675808425693/10000000000000 : ℚ),(837904212847/5000000000000 : ℚ)⟩, ⟨(5936547467627/10000000000000 : ℚ),(1484136866907/2500000000000 : ℚ)⟩, ⟨(740608783433/1000000000000 : ℚ),(7406087834331/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (1/8 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-34110508265351/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (69947737451793/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1219042470155663/7155000000000000 : ℚ), (-422727548191519/380000000000000 : ℚ), (-2259682514777101/2055000000000000 : ℚ)]
            pairSlope := ![(305714771838463/447187500000000 : ℚ), (1022159820518397/494000000000000 : ℚ), (2205661114863/1070312500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (91/110 : ℚ), (2741/3456 : ℚ)]
            pairUpper := ![(1583/2776 : ℚ), (143/162 : ℚ), (197/216 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5016251215491/10000000000000 : ℚ),(1254062803873/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6476642356647/10000000000000 : ℚ),(809580294581/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(2996549896557/5000000000000 : ℚ),(1198619958623/2000000000000 : ℚ)⟩, ⟨(5348171368587/10000000000000 : ℚ),(1337042842147/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2194653304641/10000000000000 : ℚ),(1097326652321/5000000000000 : ℚ)⟩, ⟨(7140304978881/10000000000000 : ℚ),(3570152489441/5000000000000 : ℚ)⟩, ⟨(7798905940657/10000000000000 : ℚ),(3899452970329/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-69335999714111/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (28135462612411/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6426713493509/38160000000000 : ℚ), (-431767107094131/380000000000000 : ℚ), (-384618233914353/342500000000000 : ℚ)]
            pairSlope := ![(39921387913699/59625000000000 : ℚ), (206597571985827/98800000000000 : ℚ), (5572209577743/2675781250000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (91/110 : ℚ), (2741/3456 : ℚ)]
            pairUpper := ![(1583/2776 : ℚ), (143/162 : ℚ), (197/216 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4952571408149/10000000000000 : ℚ),(99051428163/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3197211660501/5000000000000 : ℚ),(6394423321003/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(5936547467627/10000000000000 : ℚ),(1484136866907/2500000000000 : ℚ)⟩, ⟨(5286546782271/10000000000000 : ℚ),(82602293473/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(266734387663/1250000000000 : ℚ),(426775020261/2000000000000 : ℚ)⟩, ⟨(886988166889/1250000000000 : ℚ),(7095905335113/10000000000000 : ℚ)⟩, ⟨(7763084372379/10000000000000 : ℚ),(388154218619/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-190375466879073/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (374809202016219/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-29432437016874571/107510000000000000 : ℚ), (-422727548191519/380000000000000 : ℚ), (-24998603982781333/20015000000000000 : ℚ)]
            pairSlope := ![(18820969163993/20998046875000 : ℚ), (1022159820518397/494000000000000 : ℚ), (174284256947661/78183593750000 : ℚ)]
            pairLower := ![(51/128 : ℚ), (91/110 : ℚ), (3893/4608 : ℚ)]
            pairUpper := ![(889/1388 : ℚ), (143/162 : ℚ), (305/324 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2799639218809/5000000000000 : ℚ),(5599278437619/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216903473389/312500000000 : ℚ),(6940911148449/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(2996549896557/5000000000000 : ℚ),(1198619958623/2000000000000 : ℚ)⟩, ⟨(1585711692669/2500000000000 : ℚ),(6342846770677/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1501596337829/5000000000000 : ℚ),(3003192675659/10000000000000 : ℚ)⟩, ⟨(7140304978881/10000000000000 : ℚ),(3570152489441/5000000000000 : ℚ)⟩, ⟨(8494504263857/10000000000000 : ℚ),(4247252131929/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-77552513683803/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (30213771501177/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14664010931561189/53755000000000000 : ℚ), (-431767107094131/380000000000000 : ℚ), (-25589073624300557/20015000000000000 : ℚ)]
            pairSlope := ![(185722280103157/209980468750000 : ℚ), (206597571985827/98800000000000 : ℚ), (176521611848139/78183593750000 : ℚ)]
            pairLower := ![(51/128 : ℚ), (91/110 : ℚ), (3893/4608 : ℚ)]
            pairUpper := ![(889/1388 : ℚ), (143/162 : ℚ), (305/324 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5539465263127/10000000000000 : ℚ),(692433157891/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6866766250267/10000000000000 : ℚ),(1716691562567/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(5936547467627/10000000000000 : ℚ),(1484136866907/2500000000000 : ℚ)⟩, ⟨(3144798480131/5000000000000 : ℚ),(6289596960263/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2937032896073/10000000000000 : ℚ),(1468516448037/5000000000000 : ℚ)⟩, ⟨(886988166889/1250000000000 : ℚ),(7095905335113/10000000000000 : ℚ)⟩, ⟨(8468876118881/10000000000000 : ℚ),(4234438059441/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-154454213359977/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (328573708138899/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2780611983789/16074218750000 : ℚ), (-12966726356443699/12065000000000000 : ℚ), (-39145187818327/40000000000000 : ℚ)]
            pairSlope := ![(8898550697907/12859375000000 : ℚ), (76352693643413/37703125000000 : ℚ), (1199336553801/625000000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (915/1124 : ℚ), (3875/5184 : ℚ)]
            pairUpper := ![(899/1560 : ℚ), (529/605 : ℚ), (511/576 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2271385490587/5000000000000 : ℚ),(181710839247/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1521174574717/2500000000000 : ℚ),(6084698298869/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(5738097371553/10000000000000 : ℚ),(2869048685777/5000000000000 : ℚ)⟩, ⟨(1139405040659/2500000000000 : ℚ),(4557620162637/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2257952243087/10000000000000 : ℚ),(141122015193/625000000000 : ℚ)⟩, ⟨(278388181609/400000000000 : ℚ),(3479852270113/5000000000000 : ℚ)⟩, ⟨(7237619128537/10000000000000 : ℚ),(3618809564269/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-62676244814117/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (131921572587783/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11262233886357/65840000000000 : ℚ), (-45001108756208379/41021000000000000 : ℚ), (-7220672828731991/7240000000000000 : ℚ)]
            pairSlope := ![(69748016868231/102875000000000 : ℚ), (41949448122536339/20510500000000000 : ℚ), (218913661206837/113125000000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (915/1124 : ℚ), (3875/5184 : ℚ)]
            pairUpper := ![(899/1560 : ℚ), (529/605 : ℚ), (511/576 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2238437314789/5000000000000 : ℚ),(4476874629579/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2998217558813/5000000000000 : ℚ),(5996435117627/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2839688202217/5000000000000 : ℚ),(1135875280887/2000000000000 : ℚ)⟩, ⟨(898355971793/2000000000000 : ℚ),(2245889929483/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1098288689489/5000000000000 : ℚ),(2196577378979/10000000000000 : ℚ)⟩, ⟨(6913147414773/10000000000000 : ℚ),(3456573707387/5000000000000 : ℚ)⟩, ⟨(3597208825821/5000000000000 : ℚ),(7194417651643/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-35586348261423/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (359191342069713/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3065841457086169217/10543930000000000000 : ℚ), (-12966726356443699/12065000000000000 : ℚ), (-9102624112734587/7890000000000000 : ℚ)]
            pairSlope := ![(15314958110631933/16474890625000000 : ℚ), (76352693643413/37703125000000 : ℚ), (10905490337409/5136718750000 : ℚ)]
            pairLower := ![(9085/22208 : ℚ), (915/1124 : ℚ), (5603/6912 : ℚ)]
            pairUpper := ![(509/780 : ℚ), (529/605 : ℚ), (799/864 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5233286509031/10000000000000 : ℚ),(654160813629/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6651691519809/10000000000000 : ℚ),(665169151981/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(44758117089/500000000000 : ℚ),(895162341781/10000000000000 : ℚ)⟩, ⟨(5738097371553/10000000000000 : ℚ),(2869048685777/5000000000000 : ℚ)⟩, ⟨(567290630987/1000000000000 : ℚ),(5672906309871/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1579256195691/5000000000000 : ℚ),(3158512391383/10000000000000 : ℚ)⟩, ⟨(278388181609/400000000000 : ℚ),(3479852270113/5000000000000 : ℚ)⟩, ⟨(253010893971/312500000000 : ℚ),(8096348607073/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-72392682254379/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (144592877807499/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1529125919072673699/5271965000000000000 : ℚ), (-45001108756208379/41021000000000000 : ℚ), (-9304244557963871/7890000000000000 : ℚ)]
            pairSlope := ![(30256806091915221/32949781250000000 : ℚ), (41949448122536339/20510500000000000 : ℚ), (22059759564603/10273437500000 : ℚ)]
            pairLower := ![(9085/22208 : ℚ), (915/1124 : ℚ), (5603/6912 : ℚ)]
            pairUpper := ![(509/780 : ℚ), (529/605 : ℚ), (799/864 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5170905875311/10000000000000 : ℚ),(323181617207/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102693805261/156250000000 : ℚ),(1314480707341/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26751158809/312500000000 : ℚ),(856037081889/10000000000000 : ℚ)⟩, ⟨(2839688202217/5000000000000 : ℚ),(1135875280887/2000000000000 : ℚ)⟩, ⟨(5613664528769/10000000000000 : ℚ),(561366452877/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(123672669537/400000000000 : ℚ),(1545908369213/5000000000000 : ℚ)⟩, ⟨(6913147414773/10000000000000 : ℚ),(3456573707387/5000000000000 : ℚ)⟩, ⟨(2016187231209/2500000000000 : ℚ),(8064748924837/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-90085284574879/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (233995556039121/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-104084598962/2830810546875 : ℚ), (-7397253424304083/8930000000000000 : ℚ), (-5102678347853441/8575000000000000 : ℚ)]
          pairSlope := ![(58573793934607/181171875000000 : ℚ), (3845361967175527/2232500000000000 : ℚ), (96060781271223/66992187500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (49/68 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(3271/7616 : ℚ), (915/1124 : ℚ), (5603/6912 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2649567193377/10000000000000 : ℚ),(1324783596689/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4333251037761/10000000000000 : ℚ),(2166625518881/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1020880112737/10000000000000 : ℚ),(510440056369/5000000000000 : ℚ)⟩, ⟨(5738097371553/10000000000000 : ℚ),(2869048685777/5000000000000 : ℚ)⟩, ⟨(567290630987/1000000000000 : ℚ),(5672906309871/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-7238540747653/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (93015341507011/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-824219898872093/23190000000000000 : ℚ), (-3005900235185091/3572000000000000 : ℚ), (-5155548306870097/8575000000000000 : ℚ)]
          pairSlope := ![(56274580561787/181171875000000 : ℚ), (7730683878713911/4465000000000000 : ℚ), (12010091570937/8374023437500 : ℚ)]
          pairLower := ![(1/8 : ℚ), (49/68 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(3271/7616 : ℚ), (915/1124 : ℚ), (5603/6912 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8078728513/31250000000 : ℚ),(2585193124161/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8455940137/20000000000 : ℚ),(4227970068501/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(489319393083/5000000000000 : ℚ),(978638786167/10000000000000 : ℚ)⟩, ⟨(2839688202217/5000000000000 : ℚ),(1135875280887/2000000000000 : ℚ)⟩, ⟨(5613664528769/10000000000000 : ℚ),(561366452877/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-120045420461413/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (280360757698281/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-270343906531650597/2138480000000000000 : ℚ), (-7397253424304083/8930000000000000 : ℚ), (-1089338917155077/1308125000000000 : ℚ)]
          pairSlope := ![(7876662426460191/13365500000000000 : ℚ), (3845361967175527/2232500000000000 : ℚ), (285834445367661/163515625000000 : ℚ)]
          pairLower := ![(1613/6240 : ℚ), (49/68 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(2081/3808 : ℚ), (915/1124 : ℚ), (9059/10368 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(882686915157/2500000000000 : ℚ),(3530747660629/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5191865883301/10000000000000 : ℚ),(2595932941651/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(259187707149/10000000000000 : ℚ),(5183754143/200000000000 : ℚ)⟩, ⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(19563784907/100000000000 : ℚ),(1956378490701/10000000000000 : ℚ)⟩, ⟨(5738097371553/10000000000000 : ℚ),(2869048685777/5000000000000 : ℚ)⟩, ⟨(3473043607889/5000000000000 : ℚ),(6946087215779/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-48486616196463/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (112040053303959/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-665118440299129/5346200000000000 : ℚ), (-3005900235185091/3572000000000000 : ℚ), (-340643685125713/402500000000000 : ℚ)]
          pairSlope := ![(960640498047867/1670687500000000 : ℚ), (7730683878713911/4465000000000000 : ℚ), (2764422818613/1572265625000 : ℚ)]
          pairLower := ![(1613/6240 : ℚ), (49/68 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(2081/3808 : ℚ), (915/1124 : ℚ), (9059/10368 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3463329728317/10000000000000 : ℚ),(1731664864159/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2546364847817/5000000000000 : ℚ),(1018545939127/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(60558749317/2500000000000 : ℚ),(242234997269/10000000000000 : ℚ)⟩, ⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(474538709691/2500000000000 : ℚ),(379630967753/2000000000000 : ℚ)⟩, ⟨(2839688202217/5000000000000 : ℚ),(1135875280887/2000000000000 : ℚ)⟩, ⟨(6899370947763/10000000000000 : ℚ),(1724842736941/2500000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (3/8 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-139347672623877/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (307955765417607/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3258384953943651/18610000000000000 : ℚ), (-199013257583018983/192850000000000000 : ℚ), (-7199839892419619/8315000000000000 : ℚ)]
            pairSlope := ![(162538775655843/232625000000000 : ℚ), (190388941721583243/96425000000000000 : ℚ), (115728007895901/64960937500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (829/1038 : ℚ), (7277/10368 : ℚ)]
            pairUpper := ![(2013/3464 : ℚ), (243/281 : ℚ), (745/864 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1024615239881/2500000000000 : ℚ),(163938438381/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(570288454477/1000000000000 : ℚ),(5702884544771/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(5449596884537/10000000000000 : ℚ),(2724798442269/5000000000000 : ℚ)⟩, ⟨(3844987597491/10000000000000 : ℚ),(961246899373/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1154749842019/5000000000000 : ℚ),(2309499684039/10000000000000 : ℚ)⟩, ⟨(3377535164687/5000000000000 : ℚ),(10808112527/16000000000 : ℚ)⟩, ⟨(6702469273933/10000000000000 : ℚ),(3351234636967/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-56438459274159/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (24681614623787/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-161145567990799/930500000000000 : ℚ), (-202988907084345843/192850000000000000 : ℚ), (-3660677076353151/4157500000000000 : ℚ)]
            pairSlope := ![(398250956999903/581562500000000 : ℚ), (48035604132161097/24106250000000000 : ℚ), (116456222898333/64960937500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (829/1038 : ℚ), (7277/10368 : ℚ)]
            pairUpper := ![(2013/3464 : ℚ), (243/281 : ℚ), (745/864 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4031318519581/10000000000000 : ℚ),(2015659259791/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2804728934521/5000000000000 : ℚ),(5609457869043/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1347169511517/2500000000000 : ℚ),(5388678046069/10000000000000 : ℚ)⟩, ⟨(755505809557/2000000000000 : ℚ),(1888764523893/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2247663027231/10000000000000 : ℚ),(70239469601/312500000000 : ℚ)⟩, ⟨(83827185637/125000000000 : ℚ),(6706174850961/10000000000000 : ℚ)⟩, ⟨(6652991341571/10000000000000 : ℚ),(1663247835393/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-166012944803317/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (68769644348007/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4030818508443374961/13231430000000000000 : ℚ), (-199013257583018983/192850000000000000 : ℚ), (-58080243013768909/54650000000000000 : ℚ)]
            pairSlope := ![(39541030711274703/41348218750000000 : ℚ), (190388941721583243/96425000000000000 : ℚ), (26940560492817/13342285156250 : ℚ)]
            pairLower := ![(5209/12480 : ℚ), (829/1038 : ℚ), (10733/13824 : ℚ)]
            pairUpper := ![(1147/1732 : ℚ), (243/281 : ℚ), (1177/1296 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1220683417671/2500000000000 : ℚ),(976546734137/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1591889915463/2500000000000 : ℚ),(6367559661853/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(945055653823/10000000000000 : ℚ),(14766494591/156250000000 : ℚ)⟩, ⟨(5449596884537/10000000000000 : ℚ),(2724798442269/5000000000000 : ℚ)⟩, ⟨(2524678000689/5000000000000 : ℚ),(5049356001379/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(410820346549/1250000000000 : ℚ),(3286562772393/10000000000000 : ℚ)⟩, ⟨(3377535164687/5000000000000 : ℚ),(10808112527/16000000000 : ℚ)⟩, ⟨(3855076049717/5000000000000 : ℚ),(1542030419887/2000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-67456774721277/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (138238879302381/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2012099618281380371/6615715000000000000 : ℚ), (-202988907084345843/192850000000000000 : ℚ), (-7409871201787023/6831250000000000 : ℚ)]
            pairSlope := ![(39091274416672023/41348218750000000 : ℚ), (48035604132161097/24106250000000000 : ℚ), (217667122856001/106738281250000 : ℚ)]
            pairLower := ![(5209/12480 : ℚ), (829/1038 : ℚ), (10733/13824 : ℚ)]
            pairUpper := ![(1147/1732 : ℚ), (243/281 : ℚ), (1177/1296 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2409170525759/5000000000000 : ℚ),(4818341051519/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1256717084567/2000000000000 : ℚ),(1570896355709/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(226164471449/2500000000000 : ℚ),(904657885797/10000000000000 : ℚ)⟩, ⟨(1347169511517/2500000000000 : ℚ),(5388678046069/10000000000000 : ℚ)⟩, ⟨(2492931618811/5000000000000 : ℚ),(4985863237623/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(128781268749/400000000000 : ℚ),(1609765859363/5000000000000 : ℚ)⟩, ⟨(83827185637/125000000000 : ℚ),(6706174850961/10000000000000 : ℚ)⟩, ⟨(7673111667943/10000000000000 : ℚ),(959138958493/1250000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-25041360391281/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (57578230601397/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-917681526236429/5190000000000000 : ℚ), (-177530451471255041/180595000000000000 : ℚ), (-595598053451559/782500000000000 : ℚ)]
            pairSlope := ![(45688213720877/64875000000000 : ℚ), (86491103276772621/45148750000000000 : ℚ), (4031138009169/2445312500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (743/952 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(557/952 : ℚ), (443/519 : ℚ), (1447/1728 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(920638249679/2500000000000 : ℚ),(3682552998717/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5331317648277/10000000000000 : ℚ),(2665658824139/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1280236029111/2500000000000 : ℚ),(1024188823289/2000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1176140677799/5000000000000 : ℚ),(2352281355599/10000000000000 : ℚ)⟩, ⟨(1304272057941/2000000000000 : ℚ),(3260680144853/5000000000000 : ℚ)⟩, ⟨(6192940978887/10000000000000 : ℚ),(774117622361/1250000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-50610748916851/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (115139134991243/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7263187329167/41520000000000 : ℚ), (-361831772619517141/361190000000000000 : ℚ), (-2417058401391423/3130000000000000 : ℚ)]
            pairSlope := ![(44789477131273/64875000000000 : ℚ), (43605328984957593/22574375000000000 : ℚ), (20237519236797/12226562500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (743/952 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(557/952 : ℚ), (443/519 : ℚ), (1447/1728 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3615053494059/10000000000000 : ℚ),(180752674703/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81774953829/156250000000 : ℚ),(5233597045057/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2528934808389/5000000000000 : ℚ),(5057869616779/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(572519373471/2500000000000 : ℚ),(458015498777/2000000000000 : ℚ)⟩, ⟨(1617484105551/2500000000000 : ℚ),(1293987284441/2000000000000 : ℚ)⟩, ⟨(1534557582091/2500000000000 : ℚ),(1227646065673/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-154609725478979/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (328781966045931/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2566188987927842313/8116630000000000000 : ℚ), (-177530451471255041/180595000000000000 : ℚ), (-3780120049383807/3872500000000000 : ℚ)]
            pairSlope := ![(124056408985740217/126822343750000000 : ℚ), (86491103276772621/45148750000000000 : ℚ), (116030392085079/60507812500000 : ℚ)]
            pairLower := ![(11751/27712 : ℚ), (743/952 : ℚ), (95/128 : ℚ)]
            pairUpper := ![(319/476 : ℚ), (443/519 : ℚ), (2311/2592 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4547344867027/10000000000000 : ℚ),(1136836216757/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(761069365847/1250000000000 : ℚ),(6088554926777/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(986276717321/10000000000000 : ℚ),(493138358661/5000000000000 : ℚ)⟩, ⟨(1280236029111/2500000000000 : ℚ),(1024188823289/2000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(424234598849/1250000000000 : ℚ),(3393876790793/10000000000000 : ℚ)⟩, ⟨(1304272057941/2000000000000 : ℚ),(3260680144853/5000000000000 : ℚ)⟩, ⟨(1467152831167/2000000000000 : ℚ),(1833941038959/2500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-62740519568339/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (132007647717231/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1281842775995497077/4058315000000000000 : ℚ), (-361831772619517141/361190000000000000 : ℚ), (-7704536249214501/7745000000000000 : ℚ)]
            pairSlope := ![(122725575588940821/126822343750000000 : ℚ), (43605328984957593/22574375000000000 : ℚ), (29252490169221/15126953125000 : ℚ)]
            pairLower := ![(11751/27712 : ℚ), (743/952 : ℚ), (95/128 : ℚ)]
            pairUpper := ![(319/476 : ℚ), (443/519 : ℚ), (2311/2592 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4481465683451/10000000000000 : ℚ),(1120366420863/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(600034762351/1000000000000 : ℚ),(6000347623511/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(94486362239/1000000000000 : ℚ),(944863622391/10000000000000 : ℚ)⟩, ⟨(2528934808389/5000000000000 : ℚ),(5057869616779/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3326635811513/10000000000000 : ℚ),(1663317905757/5000000000000 : ℚ)⟩, ⟨(1617484105551/2500000000000 : ℚ),(1293987284441/2000000000000 : ℚ)⟩, ⟨(7293795922669/10000000000000 : ℚ),(729379592267/1000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 2 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (1/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (1/8 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-262099851297/200000000000000 : ℚ), (-17/10 : ℚ), (-4696893260673/40000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (236814924429/8000000000000 : ℚ), (27/10 : ℚ), (100365341858739/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1089155791773/38456000000000 : ℚ), (-1232660904895069/2755000000000000 : ℚ), (-399382533213133/2998750000000000 : ℚ)]
          pairSlope := ![(27874937479403/1502187500000000 : ℚ), (164446614989007/137750000000000 : ℚ), (132477715872531/187421875000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (20/39 : ℚ), (271/1296 : ℚ)]
          pairUpper := ![(2559/8992 : ℚ), (49/68 : ℚ), (43/64 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172679899289/2500000000000 : ℚ),(690719597157/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(109636539087/10000000000000 : ℚ),(6852283693/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(464654360457/2500000000000 : ℚ),(1858617441829/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(29242437939/2000000000000 : ℚ),(285570683/19531250000 : ℚ)⟩]
          upperPowers := ![⟨(4200372241/125000000000 : ℚ),(336029779281/10000000000000 : ℚ)⟩, ⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-94507770977/80000000000000 : ℚ), (-7/4 : ℚ), (-9203126724509/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (422434734953/16000000000000 : ℚ), (11/4 : ℚ), (38915111370619/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1274853981811319/48070000000000000 : ℚ), (-123874853354011/275500000000000 : ℚ), (-3160458781778953/23990000000000000 : ℚ)]
          pairSlope := ![(13290438371667/751093750000000 : ℚ), (204483229079337/172187500000000 : ℚ), (260397240588567/374843750000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (20/39 : ℚ), (271/1296 : ℚ)]
          pairUpper := ![(2559/8992 : ℚ), (49/68 : ℚ), (43/64 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(328683097303/5000000000000 : ℚ),(657366194607/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(96007894307/10000000000000 : ℚ),(24001973577/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(221108587333/1250000000000 : ℚ),(353773739733/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(33801953841/2500000000000 : ℚ),(27041563073/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(157782368267/5000000000000 : ℚ),(63112947307/2000000000000 : ℚ)⟩, ⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩] }
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-4864226851073/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (7448929776351/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(59511611499791/5065000000000000 : ℚ), (-734365735045809/3290000000000000 : ℚ), (-663288540372453/46925000000000000 : ℚ)]
            pairSlope := ![(-15110786224269/316562500000000 : ℚ), (16120298696619/20562500000000 : ℚ), (121681587856671/366601562500000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (3/8 : ℚ), (7/162 : ℚ)]
            pairUpper := ![(365/2592 : ℚ), (457/780 : ℚ), (3427/6912 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71532747809/5000000000000 : ℚ),(143065495619/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21553616251/312500000000 : ℚ),(689715720033/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3142362323/625000000000 : ℚ),(50277797169/10000000000000 : ℚ)⟩, ⟨(1180560687711/5000000000000 : ℚ),(2361121375423/10000000000000 : ℚ)⟩, ⟨(376078080077/2500000000000 : ℚ),(1504312320309/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-370285046549/16000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (14026071367341/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(110192574990061/10130000000000000 : ℚ), (-36444611802121/164500000000000 : ℚ), (-641604933926207/46925000000000000 : ℚ)]
            pairSlope := ![(-14206364428689/316562500000000 : ℚ), (990208855701/1285156250000 : ℚ), (117505753550559/366601562500000 : ℚ)]
            pairLower := ![(-1/4 : ℚ), (3/8 : ℚ), (7/162 : ℚ)]
            pairUpper := ![(365/2592 : ℚ), (457/780 : ℚ), (3427/6912 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3306116487/250000000000 : ℚ),(132244659481/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127509739703/2000000000000 : ℚ),(159387174629/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(45583653951/10000000000000 : ℚ),(712244593/156250000000 : ℚ)⟩, ⟨(459768685487/2000000000000 : ℚ),(574710856859/2500000000000 : ℚ)⟩, ⟨(45389307083/312500000000 : ℚ),(1452457826657/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-17882488669529/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (84540610273329/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(15709838816763/2300000000000000 : ℚ), (-208480744903387/593500000000000 : ℚ), (-1947284167211767/20635000000000000 : ℚ)]
            pairSlope := ![(14419796718753/143750000000000 : ℚ), (4753503531387/4636718750000 : ℚ), (181542912852969/322421875000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (15/32 : ℚ), (121/648 : ℚ)]
            pairUpper := ![(379/1296 : ℚ), (257/390 : ℚ), (2021/3456 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(262977774551/5000000000000 : ℚ),(525955549103/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1565566856913/10000000000000 : ℚ),(782783428457/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(107712965789/10000000000000 : ℚ),(10771296579/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1412707977/39062500000 : ℚ),(361653242113/10000000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(1174491747419/5000000000000 : ℚ),(2348983494839/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-1394507787811/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (6522861636797/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(29397889325397/4600000000000000 : ℚ), (-4171482268921141/11870000000000000 : ℚ), (-191337747554141/2063500000000000 : ℚ)]
            pairSlope := ![(27151795574937/287500000000000 : ℚ), (1506405932967/1483750000000 : ℚ), (88604415774873/161210937500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (15/32 : ℚ), (121/648 : ℚ)]
            pairUpper := ![(379/1296 : ℚ), (257/390 : ℚ), (2021/3456 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99607699129/2000000000000 : ℚ),(249019247823/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1482468553817/10000000000000 : ℚ),(741234276909/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(99044075427/10000000000000 : ℚ),(24761018857/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(340090165277/10000000000000 : ℚ),(170045082639/5000000000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(2286807427893/10000000000000 : ℚ),(1143403713947/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/4 : ℚ)
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-39084610463067/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (27663277743639/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(9842328860661087/1938695000000000000 : ℚ), (-640154290784657/1615000000000000 : ℚ), (-1935343823719101/5660000000000000 : ℚ)]
            pairSlope := ![(3208868595978493/24233687500000000 : ℚ), (441809183128131/403750000000000 : ℚ), (93501036959679/88437500000000 : ℚ)]
            pairLower := ![(-71/1904 : ℚ), (20/39 : ℚ), (703/1728 : ℚ)]
            pairUpper := ![(2923/8992 : ℚ), (37/56 : ℚ), (47/64 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1149547366559/10000000000000 : ℚ),(7184671041/62500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(640353651473/2500000000000 : ℚ),(2561414605893/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(278180567/2000000000000 : ℚ),(347725709/2500000000000 : ℚ)⟩, ⟨(1647807781161/10000000000000 : ℚ),(823903890581/5000000000000 : ℚ)⟩, ⟨(55117727319/625000000000 : ℚ),(176376727421/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(48120019677/1000000000000 : ℚ),(481200196771/10000000000000 : ℚ)⟩, ⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-15461700481287/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (54138337098593/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(36254329634983/7573027343750000 : ℚ), (-64168673060503/161500000000000 : ℚ), (-620084661979/1811200000000 : ℚ)]
            pairSlope := ![(151722407974487/1211684375000000 : ℚ), (219147883786377/201875000000000 : ℚ), (18550207644201/17687500000000 : ℚ)]
            pairLower := ![(-71/1904 : ℚ), (20/39 : ℚ), (703/1728 : ℚ)]
            pairUpper := ![(2923/8992 : ℚ), (37/56 : ℚ), (47/64 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1104407177233/10000000000000 : ℚ),(552203588617/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2460833504481/10000000000000 : ℚ),(1230416752241/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1179984663/10000000000000 : ℚ),(147498083/1250000000000 : ℚ)⟩, ⟨(1593693563899/10000000000000 : ℚ),(15936935639/100000000000 : ℚ)⟩, ⟨(421552693197/5000000000000 : ℚ),(168621077279/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(454908887963/10000000000000 : ℚ),(113727221991/2500000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-63823483612167/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (188351391844737/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14891950943027933/410230000000000000 : ℚ), (-9511073922495223/17860000000000000 : ℚ), (-9474060002699221/19730000000000000 : ℚ)]
            pairSlope := ![(427411053957167/1281968750000000 : ℚ), (1171539236895027/893000000000000 : ℚ), (49013107920639/38535156250000 : ℚ)]
            pairLower := ![(53/448 : ℚ), (457/780 : ℚ), (3427/6912 : ℚ)]
            pairUpper := ![(1997/4496 : ℚ), (49/68 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1877161282709/10000000000000 : ℚ),(187716128271/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(697597747573/2000000000000 : ℚ),(1743994368933/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(31411900283/10000000000000 : ℚ),(7852975071/2500000000000 : ℚ)⟩, ⟨(1180560687711/5000000000000 : ℚ),(2361121375423/10000000000000 : ℚ)⟩, ⟨(376078080077/2500000000000 : ℚ),(1504312320309/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4366664173/39062500000 : ℚ),(1117866028289/10000000000000 : ℚ)⟩, ⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-25478622811107/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (74395056943559/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14407728609579581/410230000000000000 : ℚ), (-599059267815373/1116250000000000 : ℚ), (-4769102564521841/9865000000000000 : ℚ)]
            pairSlope := ![(411174624510657/1281968750000000 : ℚ), (146043934138791/111625000000000 : ℚ), (97725538187343/77070312500000 : ℚ)]
            pairLower := ![(53/448 : ℚ), (457/780 : ℚ), (3427/6912 : ℚ)]
            pairUpper := ![(1997/4496 : ℚ), (49/68 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1819901629363/10000000000000 : ℚ),(454975407341/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1690796748717/5000000000000 : ℚ),(676318699487/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(28232159757/10000000000000 : ℚ),(14116079879/5000000000000 : ℚ)⟩, ⟨(459768685487/2000000000000 : ℚ),(574710856859/2500000000000 : ℚ)⟩, ⟨(45389307083/312500000000 : ℚ),(1452457826657/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(134176778139/1250000000000 : ℚ),(1073414225113/10000000000000 : ℚ)⟩, ⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-23395429942399/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (100125590560461/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2271423951550127/666725000000000000 : ℚ), (-734365735045809/3290000000000000 : ℚ), (-296869066891939/1582000000000000 : ℚ)]
            pairSlope := ![(6383698156335663/41670312500000000 : ℚ), (16120298696619/20562500000000 : ℚ), (24132438713097/30898437500000 : ℚ)]
            pairLower := ![(-99/4496 : ℚ), (3/8 : ℚ), (61/216 : ℚ)]
            pairUpper := ![(223/648 : ℚ), (457/780 : ℚ), (6883/10368 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(688100880657/10000000000000 : ℚ),(344050440329/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1854177602971/10000000000000 : ℚ),(463544400743/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(335416179/10000000000000 : ℚ),(16770809/500000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(164564225723/5000000000000 : ℚ),(329128451447/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(112253685869/2000000000000 : ℚ),(280634214673/5000000000000 : ℚ)⟩, ⟨(1180560687711/5000000000000 : ℚ),(2361121375423/10000000000000 : ℚ)⟩, ⟨(206777617051/625000000000 : ℚ),(3308441872817/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-9167590132733/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (38819420757799/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(4301780827177927/1333450000000000000 : ℚ), (-36444611802121/164500000000000 : ℚ), (-3682052270677827/19775000000000000 : ℚ)]
            pairSlope := ![(12105205942563873/83340625000000000 : ℚ), (990208855701/1285156250000 : ℚ), (237524227492113/308984375000000 : ℚ)]
            pairLower := ![(-99/4496 : ℚ), (3/8 : ℚ), (61/216 : ℚ)]
            pairUpper := ![(223/648 : ℚ), (457/780 : ℚ), (6883/10368 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(327413933311/5000000000000 : ℚ),(654827866623/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(882259562677/5000000000000 : ℚ),(352903825071/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(277156107/10000000000000 : ℚ),(69289027/2500000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(308964961517/10000000000000 : ℚ),(154482480759/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5321169673/100000000000 : ℚ),(532116967301/10000000000000 : ℚ)⟩, ⟨(459768685487/2000000000000 : ℚ),(574710856859/2500000000000 : ℚ)⟩, ⟨(324136283179/1000000000000 : ℚ),(3241362831791/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-45063936304227/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (30257249161113/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-20693505619061419/478663000000000000 : ℚ), (-208480744903387/593500000000000 : ℚ), (-1369477481905607/4317500000000000 : ℚ)]
            pairSlope := ![(13499590924270701/37395546875000000 : ℚ), (4753503531387/4636718750000 : ℚ), (136946496861153/134921875000000 : ℚ)]
            pairLower := ![(2361/17984 : ℚ), (15/32 : ℚ), (337/864 : ℚ)]
            pairUpper := ![(149/324 : ℚ), (257/390 : ℚ), (3749/5184 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1325409891299/10000000000000 : ℚ),(13254098913/100000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2801597144547/10000000000000 : ℚ),(700399286137/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41606977843/10000000000000 : ℚ),(10401744461/2500000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(787070486671/10000000000000 : ℚ),(49191905417/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(49112426117/400000000000 : ℚ),(613905326463/5000000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(4168465470897/10000000000000 : ℚ),(2084232735449/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-17874152916113/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (59371168021979/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-200680731827527391/4786630000000000000 : ℚ), (-4171482268921141/11870000000000000 : ℚ), (-2739057459905447/8635000000000000 : ℚ)]
            pairSlope := ![(26025985942208001/74791093750000000 : ℚ), (1506405932967/1483750000000 : ℚ), (271397325770289/269843750000000 : ℚ)]
            pairLower := ![(2361/17984 : ℚ), (15/32 : ℚ), (337/864 : ℚ)]
            pairUpper := ![(149/324 : ℚ), (257/390 : ℚ), (3749/5184 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(319181302073/2500000000000 : ℚ),(1276725208293/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(337336181943/1250000000000 : ℚ),(539737891109/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(37590374829/10000000000000 : ℚ),(3759037483/1000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(750878095911/10000000000000 : ℚ),(93859761989/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(118103688167/1000000000000 : ℚ),(1181036881671/10000000000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(102536559117/250000000000 : ℚ),(4101462364681/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 2 (5/16 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-63754714550051/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (188223585245757/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-53277851409951/1406750000000000 : ℚ), (-1957442442234527/2819125000000000 : ℚ), (-11973392327453769/30670000000000000 : ℚ)]
          pairSlope := ![(292024885191313/879218750000000 : ℚ), (8715606383956017/5638250000000000 : ℚ), (54074496047193/47921875000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (257/390 : ℚ), (1157/2592 : ℚ)]
          pairUpper := ![(7875/17984 : ℚ), (743/952 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(375027732647/2000000000000 : ℚ),(468784665809/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(697124389799/2000000000000 : ℚ),(871405487249/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(17701317943/156250000000 : ℚ),(1132884348353/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(134460133513/1250000000000 : ℚ),(215136213621/2000000000000 : ℚ)⟩, ⟨(1280236029111/2500000000000 : ℚ),(1024188823289/2000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-25450661782683/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (74343091658077/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2061646675416457/56270000000000000 : ℚ), (-158576147837410183/225530000000000000 : ℚ), (-1501476194151447/3833750000000000 : ℚ)]
          pairSlope := ![(280809956149003/879218750000000 : ℚ), (4366743940141401/2819125000000000 : ℚ), (134320553261811/119804687500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (257/390 : ℚ), (1157/2592 : ℚ)]
          pairUpper := ![(7875/17984 : ℚ), (743/952 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1817904413047/10000000000000 : ℚ),(227238051631/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3379231439003/10000000000000 : ℚ),(844807859751/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(1088104220479/10000000000000 : ℚ),(3400325689/31250000000 : ℚ)⟩]
          upperPowers := ![⟨(1032171203583/10000000000000 : ℚ),(1007979691/9765625000 : ℚ)⟩, ⟨(2528934808389/5000000000000 : ℚ),(5057869616779/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-19327896678973/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (244574842330953/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-31397993679075439/221180000000000000 : ℚ), (-1957442442234527/2819125000000000 : ℚ), (-338936515049411/525625000000000 : ℚ)]
          pairSlope := ![(4347027258274977/6911875000000000 : ℚ), (8715606383956017/5638250000000000 : ℚ), (3953665368009/2628125000000 : ℚ)]
          pairLower := ![(149/544 : ℚ), (257/390 : ℚ), (2021/3456 : ℚ)]
          pairUpper := ![(5065/8992 : ℚ), (743/952 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1421168873453/5000000000000 : ℚ),(2842337746907/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4529163746869/10000000000000 : ℚ),(452916374687/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(37878773523/1250000000000 : ℚ),(60606037637/2000000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩, ⟨(1174491747419/5000000000000 : ℚ),(2348983494839/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1061506146693/5000000000000 : ℚ),(2123012293387/10000000000000 : ℚ)⟩, ⟨(1280236029111/2500000000000 : ℚ),(1024188823289/2000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-38876450074067/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (97347227306329/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-15479296050452811/110590000000000000 : ℚ), (-158576147837410183/225530000000000000 : ℚ), (-5486941135666641/8410000000000000 : ℚ)]
          pairSlope := ![(106223709419539/172796875000000 : ℚ), (4366743940141401/2819125000000000 : ℚ), (19799499943413/13140625000000 : ℚ)]
          pairLower := ![(149/544 : ℚ), (257/390 : ℚ), (2021/3456 : ℚ)]
          pairUpper := ![(5065/8992 : ℚ), (743/952 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2776889291003/10000000000000 : ℚ),(694222322751/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4424873968469/10000000000000 : ℚ),(442487396847/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(28403068681/1000000000000 : ℚ),(284030686811/10000000000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩, ⟨(2286807427893/10000000000000 : ℚ),(1143403713947/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(206294983137/1000000000000 : ℚ),(2062949831371/10000000000000 : ℚ)⟩, ⟨(2528934808389/5000000000000 : ℚ),(5057869616779/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.split 1 (7/8 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-47617854002779/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (156629375623539/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7614322883899/198750000000000 : ℚ), (-181798053088767001/312170000000000000 : ℚ), (-702491052827179/2466250000000000 : ℚ)]
            pairSlope := ![(1667739816677/4968750000000 : ℚ), (21602084197130541/15608500000000000 : ℚ), (71968748446899/77070312500000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (214/347 : ℚ), (671/1728 : ℚ)]
            pairUpper := ![(1553/3520 : ℚ), (571/780 : ℚ), (4657/6912 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1400525117727/10000000000000 : ℚ),(43766409929/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(725135998257/2500000000000 : ℚ),(2900543993029/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1355806183983/5000000000000 : ℚ),(2711612367967/10000000000000 : ℚ)⟩, ⟨(777647377011/10000000000000 : ℚ),(194411844253/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(27443389387/250000000000 : ℚ),(1097735575481/10000000000000 : ℚ)⟩, ⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩, ⟨(860789144687/2500000000000 : ℚ),(3443156578749/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-18906429083301/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (61530821010659/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-412628830061387/11130000000000000 : ℚ), (-183499809228274497/312170000000000000 : ℚ), (-700819027099279/2466250000000000 : ℚ)]
            pairSlope := ![(701856430649/2173828125000 : ℚ), (2697023039218677/1951062500000000 : ℚ), (71121172535613/77070312500000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (214/347 : ℚ), (671/1728 : ℚ)]
            pairUpper := ![(1553/3520 : ℚ), (571/780 : ℚ), (4657/6912 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(675229610117/5000000000000 : ℚ),(270091844047/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(699213875121/2500000000000 : ℚ),(559371100097/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1323432590839/5000000000000 : ℚ),(2646865181679/10000000000000 : ℚ)⟩, ⟨(741722836667/10000000000000 : ℚ),(185430709167/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(263432399291/2500000000000 : ℚ),(210745919433/2000000000000 : ℚ)⟩, ⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩, ⟨(1687920168993/5000000000000 : ℚ),(3375840337987/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-38455775877181/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (136911017546631/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-79996929936199/2067500000000000 : ℚ), (-3662139685715291/7570000000000000 : ℚ), (-1382386690992097/6413500000000000 : ℚ)]
            pairSlope := ![(17506452948183/51687500000000 : ℚ), (116961557332881/94625000000000 : ℚ), (100804295058417/125263671875000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (9/16 : ℚ), (107/324 : ℚ)]
            pairUpper := ![(1151/2592 : ℚ), (485/694 : ℚ), (2947/4608 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220908639/1953125000 : ℚ),(1131052231681/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1267694606913/5000000000000 : ℚ),(2535389213827/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(502186082051/10000000000000 : ℚ),(125546520513/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(558545922473/5000000000000 : ℚ),(1117091844947/10000000000000 : ℚ)⟩, ⟨(475053078717/1250000000000 : ℚ),(3800424629737/10000000000000 : ℚ)⟩, ⟨(598236204353/2000000000000 : ℚ),(1495590510883/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-15208367478189/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (53572167785059/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-309733397987477/8270000000000000 : ℚ), (-3684116490278377/7570000000000000 : ℚ), (-27460038307945793/128270000000000000 : ℚ)]
            pairSlope := ![(84224573475561/258437500000000 : ℚ), (582204609001859/473125000000000 : ℚ), (99222778746639/125263671875000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (9/16 : ℚ), (107/324 : ℚ)]
            pairUpper := ![(1151/2592 : ℚ), (485/694 : ℚ), (2947/4608 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(543155981363/5000000000000 : ℚ),(1086311962727/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(608774633921/2500000000000 : ℚ),(487019707137/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(118780902091/2500000000000 : ℚ),(95024721673/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1072657065301/10000000000000 : ℚ),(536328532651/5000000000000 : ℚ)⟩, ⟨(1866470979409/5000000000000 : ℚ),(3732941958819/10000000000000 : ℚ)⟩, ⟨(1462534381301/5000000000000 : ℚ),(2925068762603/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-15267272117431/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (210825497023227/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-40711081758447903/264966250000000000 : ℚ), (-341176906365259/661250000000000 : ℚ), (-14281233965214769/29530000000000000 : ℚ)]
          pairSlope := ![(43584966137703483/66241562500000000 : ℚ), (42758921525229/33062500000000 : ℚ), (1841446436463/1441894531250 : ℚ)]
          pairLower := ![(2559/8992 : ℚ), (9/16 : ℚ), (215/432 : ℚ)]
          pairUpper := ![(373/648 : ℚ), (571/780 : ℚ), (8113/10368 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2245187076091/10000000000000 : ℚ),(561296769023/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9760439677/25000000000 : ℚ),(3904175870801/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4200372241/125000000000 : ℚ),(336029779281/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(759884751563/5000000000000 : ℚ),(1519769503127/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2250926582483/10000000000000 : ℚ),(562731645621/2500000000000 : ℚ)⟩, ⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩, ⟨(2578597281403/5000000000000 : ℚ),(5157194562807/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-30575018419719/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (83548414344439/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-32156033423212517/211973000000000000 : ℚ), (-2749421124396757/5290000000000000 : ℚ), (-718983175884907/1476500000000000 : ℚ)]
          pairSlope := ![(1706211523476891/2649662500000000 : ℚ), (85257311353851/66125000000000 : ℚ), (36720124654761/28837890625000 : ℚ)]
          pairLower := ![(2559/8992 : ℚ), (9/16 : ℚ), (215/432 : ℚ)]
          pairUpper := ![(373/648 : ℚ), (571/780 : ℚ), (8113/10368 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2183929887121/10000000000000 : ℚ),(1091964943561/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1898827598737/5000000000000 : ℚ),(151906207899/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(157782368267/5000000000000 : ℚ),(63112947307/2000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1467660010179/10000000000000 : ℚ),(73383000509/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2189616319809/10000000000000 : ℚ),(218961631981/1000000000000 : ℚ)⟩, ⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩, ⟨(5094338988427/10000000000000 : ℚ),(1273584747107/2500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell1111RightLower : Fin 4 → ℚ := Function.update cell111RightLower 1 (3/4 : ℚ)

private def cell11110Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 1 (5/8 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-112005177777277/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (268386491246391/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4084051047955131/22910000000000000 : ℚ), (-7799008213114503/8417000000000000 : ℚ), (-26733669454441/40250000000000 : ℚ)]
          pairSlope := ![(203006285791467/286375000000000 : ℚ), (38857569583405363/21042500000000000 : ℚ), (248552198814861/163515625000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (657/866 : ℚ), (6331/10368 : ℚ)]
          pairUpper := ![(2443/4152 : ℚ), (100/119 : ℚ), (13/16 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102945935457/312500000000 : ℚ),(26354159477/80000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2485060104133/5000000000000 : ℚ),(4970120208267/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4743819864671/10000000000000 : ℚ),(148244370771/312500000000 : ℚ)⟩, ⟨(1319984348993/5000000000000 : ℚ),(2639968697987/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(298544134331/1250000000000 : ℚ),(2388353074649/10000000000000 : ℚ)⟩, ⟨(6252060964809/10000000000000 : ℚ),(625206096481/1000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-45181103390343/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (107117194138053/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-404128015535469/2291000000000000 : ℚ), (-79391431884275483/84170000000000000 : ℚ), (-1082309186092887/1610000000000000 : ℚ)]
          pairSlope := ![(124409751056481/178984375000000 : ℚ), (19569447555924861/10521250000000000 : ℚ), (248985949328757/163515625000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (657/866 : ℚ), (6331/10368 : ℚ)]
          pairUpper := ![(2443/4152 : ℚ), (100/119 : ℚ), (13/16 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3227221670737/10000000000000 : ℚ),(1613610835369/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4868963369911/10000000000000 : ℚ),(608620421239/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(584844723791/1250000000000 : ℚ),(4678757790329/10000000000000 : ℚ)⟩, ⟨(2575654723531/10000000000000 : ℚ),(643913680883/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2325850714041/10000000000000 : ℚ),(1162925357021/5000000000000 : ℚ)⟩, ⟨(61979184289/100000000000 : ℚ),(6197918428901/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-87959362412837/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (230503342896351/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-333853020902631/2270937500000000 : ℚ), (-81838766887691391/100510000000000000 : ℚ), (-20261689127527869/37902500000000000 : ℚ)]
            pairSlope := ![(345676567809783/567734375000000 : ℚ), (1709403686411343/1005100000000000 : ℚ), (98088087349431/74028320312500 : ℚ)]
            pairLower := ![(5/16 : ℚ), (571/780 : ℚ), (2929/5184 : ℚ)]
            pairUpper := ![(18507/35968 : ℚ), (1371/1732 : ℚ), (20675/27648 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(646760017741/2500000000000 : ℚ),(517408014193/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2134290212003/5000000000000 : ℚ),(4268580424007/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩, ⟨(2140655705931/10000000000000 : ℚ),(535163926483/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(831387115963/5000000000000 : ℚ),(1662774231927/10000000000000 : ℚ)⟩, ⟨(5320124935433/10000000000000 : ℚ),(2660062467717/5000000000000 : ℚ)⟩, ⟨(4562583788633/10000000000000 : ℚ),(2281291894317/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-35322967005099/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (91586641475351/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1052489999944609/7267000000000000 : ℚ), (-33243216642595239/40204000000000000 : ℚ), (-20424665715073367/37902500000000000 : ℚ)]
            pairSlope := ![(168638091700493/283867187500000 : ℚ), (17175897908885313/10051000000000000 : ℚ), (97862154870123/74028320312500 : ℚ)]
            pairLower := ![(5/16 : ℚ), (571/780 : ℚ), (2929/5184 : ℚ)]
            pairUpper := ![(18507/35968 : ℚ), (1371/1732 : ℚ), (20675/27648 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2523069071791/10000000000000 : ℚ),(157691816987/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(416302915797/1000000000000 : ℚ),(4163029157971/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩, ⟨(416082583559/2000000000000 : ℚ),(520103229449/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(321687561071/2000000000000 : ℚ),(402109451339/2500000000000 : ℚ)⟩, ⟨(5258311495229/10000000000000 : ℚ),(525831149523/1000000000000 : ℚ)⟩, ⟨(4496762420761/10000000000000 : ℚ),(2248381210381/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-112416126889371/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (269006076495423/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2083569652883287/8315000000000000 : ℚ), (-173408352079764453/188765000000000000 : ℚ), (-86609923502063/132265625000000 : ℚ)]
            pairSlope := ![(216464844720857/259843750000000 : ℚ), (2164310588357931/1179781250000000 : ℚ), (198106398323271/132265625000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (1199/1560 : ℚ), (6473/10368 : ℚ)]
            pairUpper := ![(1329/2248 : ℚ), (357/433 : ℚ), (1361/1728 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(661271334643/2000000000000 : ℚ),(51661823019/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2490797004587/5000000000000 : ℚ),(199263760367/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(4913323717053/10000000000000 : ℚ),(2456661858527/5000000000000 : ℚ)⟩, ⟨(1401453441101/5000000000000 : ℚ),(2802906882203/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2419175747109/10000000000000 : ℚ),(241917574711/1000000000000 : ℚ)⟩, ⟨(5938638142757/10000000000000 : ℚ),(2969319071379/5000000000000 : ℚ)⟩, ⟨(5248664886193/10000000000000 : ℚ),(2624332443097/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-45349949261579/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (107371761935603/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-828717517803449/3326000000000000 : ℚ), (-352981044602058263/377530000000000000 : ℚ), (-11215739944084707/16930000000000000 : ℚ)]
            pairSlope := ![(426168768337421/519687500000000 : ℚ), (17436112249995621/9438250000000000 : ℚ), (49586675287833/33066406250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (1199/1560 : ℚ), (6473/10368 : ℚ)]
            pairUpper := ![(1329/2248 : ℚ), (357/433 : ℚ), (1361/1728 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3239282090111/10000000000000 : ℚ),(25306891329/78125000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1220133658359/2500000000000 : ℚ),(4880534633437/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(969817694673/2000000000000 : ℚ),(2424544236683/5000000000000 : ℚ)⟩, ⟨(684414511973/2500000000000 : ℚ),(2737658047893/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(294553282337/1250000000000 : ℚ),(2356426258697/10000000000000 : ℚ)⟩, ⟨(735200666931/1250000000000 : ℚ),(5881605335449/10000000000000 : ℚ)⟩, ⟨(648297844183/1250000000000 : ℚ),(1037276550693/2000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (5/8 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-143712658161529/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (313994773126521/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3185458697949624623/9774710000000000000 : ℚ), (-7799008213114503/8417000000000000 : ℚ), (-20636565430163747/23090000000000000 : ℚ)]
          pairSlope := ![(152191191963528669/152729843750000000 : ℚ), (38857569583405363/21042500000000000 : ℚ), (8200290059523/4509765625000 : ℚ)]
          pairLower := ![(3271/7616 : ℚ), (657/866 : ℚ), (9787/13824 : ℚ)]
          pairUpper := ![(1405/2076 : ℚ), (100/119 : ℚ), (7/8 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2113421443551/5000000000000 : ℚ),(4226842887103/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5814718020861/10000000000000 : ℚ),(2907359010431/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1020880112737/10000000000000 : ℚ),(510440056369/5000000000000 : ℚ)⟩, ⟨(4743819864671/10000000000000 : ℚ),(148244370771/312500000000 : ℚ)⟩, ⟨(1967944448543/5000000000000 : ℚ),(3935888897087/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1742537917183/5000000000000 : ℚ),(3485075834367/10000000000000 : ℚ)⟩, ⟨(6252060964809/10000000000000 : ℚ),(625206096481/1000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-58239617403811/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (125899994758043/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3184088724130284217/9774710000000000000 : ℚ), (-79391431884275483/84170000000000000 : ℚ), (-2099746602696739/2309000000000000 : ℚ)]
          pairSlope := ![(75319610378013393/76364921875000000 : ℚ), (19569447555924861/10521250000000000 : ℚ), (5160583210392/2818603515625 : ℚ)]
          pairLower := ![(3271/7616 : ℚ), (657/866 : ℚ), (9787/13824 : ℚ)]
          pairUpper := ![(1405/2076 : ℚ), (100/119 : ℚ), (7/8 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4159972671699/10000000000000 : ℚ),(41599726717/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(715340879307/1250000000000 : ℚ),(5722727034457/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(489319393083/5000000000000 : ℚ),(978638786167/10000000000000 : ℚ)⟩, ⟨(584844723791/1250000000000 : ℚ),(4678757790329/10000000000000 : ℚ)⟩, ⟨(3868509108537/10000000000000 : ℚ),(1934254554269/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(427213230899/1250000000000 : ℚ),(3417705847193/10000000000000 : ℚ)⟩, ⟨(61979184289/100000000000 : ℚ),(6197918428901/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-133312241838539/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (59897783762901/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7448766805581923/22288375000000000 : ℚ), (-134359338706756977/156085000000000000 : ℚ), (-446072642198877/547000000000000 : ℚ)]
          pairSlope := ![(366520681775216157/362186093750000000 : ℚ), (13769434698096909/7804250000000000 : ℚ), (36781531652403/21367187500000 : ℚ)]
          pairLower := ![(14417/33216 : ℚ), (571/780 : ℚ), (4657/6912 : ℚ)]
          pairUpper := ![(767/1124 : ℚ), (357/433 : ℚ), (2225/2592 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3920948289367/10000000000000 : ℚ),(490118536171/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5546091089157/10000000000000 : ℚ),(2773045544579/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(52516337927/500000000000 : ℚ),(1050326758541/10000000000000 : ℚ)⟩, ⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩, ⟨(860789144687/2500000000000 : ℚ),(3443156578749/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3563513778303/10000000000000 : ℚ),(27839951393/78125000000 : ℚ)⟩, ⟨(5938638142757/10000000000000 : ℚ),(2969319071379/5000000000000 : ℚ)⟩, ⟨(6621807462289/10000000000000 : ℚ),(662180746229/1000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-53949740026277/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (119916759698417/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-595916001505783279/1783070000000000000 : ℚ), (-273180142084068847/312170000000000000 : ℚ), (-3964973672375563/4786250000000000 : ℚ)]
          pairSlope := ![(362945265370481709/362186093750000000 : ℚ), (13850730494331783/7804250000000000 : ℚ), (258844495360797/149570312500000 : ℚ)]
          pairLower := ![(14417/33216 : ℚ), (571/780 : ℚ), (4657/6912 : ℚ)]
          pairUpper := ![(767/1124 : ℚ), (357/433 : ℚ), (2225/2592 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1926776429509/5000000000000 : ℚ),(3853552859019/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5450761804473/10000000000000 : ℚ),(2725380902237/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1007397359559/10000000000000 : ℚ),(25184933989/250000000000 : ℚ)⟩, ⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩, ⟨(1687920168993/5000000000000 : ℚ),(3375840337987/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(349606819089/1000000000000 : ℚ),(3496068190891/10000000000000 : ℚ)⟩, ⟨(735200666931/1250000000000 : ℚ),(5881605335449/10000000000000 : ℚ)⟩, ⟨(6571451391823/10000000000000 : ℚ),(410715711989/625000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell11110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector cell1111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11110Data) reserveBounds (by decide +kernel)

private def cell11111Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-71352664273187/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (40410255523203/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-80189562115149/537500000000000 : ℚ), (-2369853358840761/3505000000000000 : ℚ), (-20383555501254093/50695000000000000 : ℚ)]
          pairSlope := ![(103442269537539/167968750000000 : ℚ), (33275012415567/21906250000000 : ℚ), (223678579903749/198027343750000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (21/32 : ℚ), (307/648 : ℚ)]
          pairUpper := ![(2695/5184 : ℚ), (1199/1560 : ℚ), (9929/13824 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2098607772739/10000000000000 : ℚ),(104930388637/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1870845163111/5000000000000 : ℚ),(3741690326223/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(1330519052753/10000000000000 : ℚ),(665259526377/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(854836783101/5000000000000 : ℚ),(1709673566203/10000000000000 : ℚ)⟩, ⟨(4913323717053/10000000000000 : ℚ),(2456661858527/5000000000000 : ℚ)⟩, ⟨(2045991501091/5000000000000 : ℚ),(4091983002183/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-1141727537133/3200000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (79971214896397/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-158053452329043/1075000000000000 : ℚ), (-2398598415107127/3505000000000000 : ℚ), (-40900705601053873/101390000000000000 : ℚ)]
          pairSlope := ![(100965685754709/167968750000000 : ℚ), (13330271315751/8762500000000 : ℚ), (111095176024053/99013671875000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (21/32 : ℚ), (307/648 : ℚ)]
          pairUpper := ![(2695/5184 : ℚ), (1199/1560 : ℚ), (9929/13824 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40775983469/200000000000 : ℚ),(2038799173451/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3635055222563/10000000000000 : ℚ),(908763805641/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(320434504631/2500000000000 : ℚ),(51269520741/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(827328318819/5000000000000 : ℚ),(1654656637639/10000000000000 : ℚ)⟩, ⟨(969817694673/2000000000000 : ℚ),(2424544236683/5000000000000 : ℚ)⟩, ⟨(80496575691/200000000000 : ℚ),(4024828784551/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-95632797802413/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (242967615518223/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-62176223146417/245500000000000 : ℚ), (-628342346311101/795625000000000 : ℚ), (-29558773657259/56300000000000 : ℚ)]
          pairSlope := ![(4026125732031/4794921875000 : ℚ), (519853876542/310791015625 : ℚ), (232122946739121/175937500000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (45/64 : ℚ), (707/1296 : ℚ)]
          pairUpper := ![(193/324 : ℚ), (157/195 : ℚ), (659/864 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(351591168391/1250000000000 : ℚ),(2812729347129/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2249700143687/5000000000000 : ℚ),(35995202299/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2469068886147/10000000000000 : ℚ),(617267221537/2500000000000 : ℚ)⟩, ⟨(5569748828591/10000000000000 : ℚ),(348109301787/625000000000 : ℚ)⟩, ⟨(2406431584319/5000000000000 : ℚ),(4812863168639/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-7692803539657/16000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (96688757237589/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-618390158281793/2455000000000000 : ℚ), (-10204344455693391/12730000000000000 : ℚ), (-2979229041908933/5630000000000000 : ℚ)]
          pairSlope := ![(63427989466107/76718750000000 : ℚ), (6683022324147/3978125000000 : ℚ), (28948297554279/21992187500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (45/64 : ℚ), (707/1296 : ℚ)]
          pairUpper := ![(193/324 : ℚ), (157/195 : ℚ), (659/864 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274742983559/1000000000000 : ℚ),(2747429835591/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4394943510799/10000000000000 : ℚ),(10987358777/25000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(2405934621449/10000000000000 : ℚ),(48118692429/200000000000 : ℚ)⟩, ⟨(688713943839/1250000000000 : ℚ),(5509711550713/10000000000000 : ℚ)⟩, ⟨(18547361341/39062500000 : ℚ),(4748124503297/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-111779754234987/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (268046264099403/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1248514400975537913/4148644000000000000 : ℚ), (-277532293685560139/377530000000000000 : ℚ), (-3155511232591711/4474375000000000 : ℚ)]
            pairSlope := ![(60473918363180201/64822562500000000 : ℚ), (15060863348660961/9438250000000000 : ℚ), (21958547740299/13982421875000 : ℚ)]
            pairLower := ![(7875/17984 : ℚ), (485/694 : ℚ), (2947/4608 : ℚ)]
            pairUpper := ![(24337/38720 : ℚ), (1199/1560 : ℚ), (16841/20736 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3287639830439/10000000000000 : ℚ),(82190995761/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(620477463193/1250000000000 : ℚ),(992763941109/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(134460133513/1250000000000 : ℚ),(215136213621/2000000000000 : ℚ)⟩, ⟨(475053078717/1250000000000 : ℚ),(3800424629737/10000000000000 : ℚ)⟩, ⟨(598236204353/2000000000000 : ℚ),(1495590510883/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(570854682861/2000000000000 : ℚ),(1427136707153/5000000000000 : ℚ)⟩, ⟨(4913323717053/10000000000000 : ℚ),(2456661858527/5000000000000 : ℚ)⟩, ⟨(1140422568311/2000000000000 : ℚ),(1425528210389/2500000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-45088488922817/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (106977413014659/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6228023408348708077/20743220000000000000 : ℚ), (-281308468681836393/377530000000000000 : ℚ), (-25574923067310653/35795000000000000 : ℚ)]
            pairSlope := ![(11945199517878671/12964512500000000 : ℚ), (15104810781364551/9438250000000000 : ℚ), (220160746744101/139824218750000 : ℚ)]
            pairLower := ![(7875/17984 : ℚ), (485/694 : ℚ), (2947/4608 : ℚ)]
            pairUpper := ![(24337/38720 : ℚ), (1199/1560 : ℚ), (16841/20736 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(805151587907/2500000000000 : ℚ),(3220606351629/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1215652420621/2500000000000 : ℚ),(972521936497/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1032171203583/10000000000000 : ℚ),(1007979691/9765625000 : ℚ)⟩, ⟨(1866470979409/5000000000000 : ℚ),(3732941958819/10000000000000 : ℚ)⟩, ⟨(1462534381301/5000000000000 : ℚ),(2925068762603/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1394383263469/5000000000000 : ℚ),(2788766526939/10000000000000 : ℚ)⟩, ⟨(969817694673/2000000000000 : ℚ),(2424544236683/5000000000000 : ℚ)⟩, ⟨(5643102673023/10000000000000 : ℚ),(44086739633/78125000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-135750608207479/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (302926346124651/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15798339158930634873/37569610000000000000 : ℚ), (-7460094464744421/8825500000000000 : ℚ), (-25940924388752507/31752500000000000 : ℚ)]
            pairSlope := ![(4184047998813947/3668907226562500 : ℚ), (15371062912207431/8825500000000000 : ℚ), (212929553561877/124033203125000 : ℚ)]
            pairLower := ![(18507/35968 : ℚ), (1027/1388 : ℚ), (6347/9216 : ℚ)]
            pairUpper := ![(1663/2420 : ℚ), (157/195 : ℚ), (1091/1296 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3992664947277/10000000000000 : ℚ),(1996332473639/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(701218393807/1250000000000 : ℚ),(5609747150457/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(831387115963/5000000000000 : ℚ),(1662774231927/10000000000000 : ℚ)⟩, ⟨(1108482006671/2500000000000 : ℚ),(886785605337/2000000000000 : ℚ)⟩, ⟨(1826586701231/5000000000000 : ℚ),(3653173402463/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1815840043539/5000000000000 : ℚ),(3631680087079/10000000000000 : ℚ)⟩, ⟨(5569748828591/10000000000000 : ℚ),(348109301787/625000000000 : ℚ)⟩, ⟨(6281933322979/10000000000000 : ℚ),(314096666149/500000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-10990991635783/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (4853353644821/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7927627190392561997/18784805000000000000 : ℚ), (-151621875311477769/176510000000000000 : ℚ), (-823438776771623/992265625000000 : ℚ)]
            pairSlope := ![(33248846321325613/29351257812500000 : ℚ), (15455538155782491/8825500000000000 : ℚ), (1070172540108/620166015625 : ℚ)]
            pairLower := ![(18507/35968 : ℚ), (1027/1388 : ℚ), (6347/9216 : ℚ)]
            pairUpper := ![(1663/2420 : ℚ), (157/195 : ℚ), (1091/1296 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(785070831127/2000000000000 : ℚ),(981338538909/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5515174596387/10000000000000 : ℚ),(1378793649097/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(321687561071/2000000000000 : ℚ),(402109451339/2500000000000 : ℚ)⟩, ⟨(873529716397/2000000000000 : ℚ),(2183824290993/5000000000000 : ℚ)⟩, ⟨(717136098771/2000000000000 : ℚ),(112052515433/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(3564194772581/10000000000000 : ℚ),(1782097386291/5000000000000 : ℚ)⟩, ⟨(688713943839/1250000000000 : ℚ),(5509711550713/10000000000000 : ℚ)⟩, ⟨(1245616365491/2000000000000 : ℚ),(48656889277/78125000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-102241890500177/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (253408692869667/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-84229790561994253/274135000000000000 : ℚ), (-5962037768896827/9290000000000000 : ℚ), (-16406889761069269/25870000000000000 : ℚ)]
            pairSlope := ![(1619508322427391/1713343750000000 : ℚ), (425774275349739/290312500000000 : ℚ), (37230628737501/25263671875000 : ℚ)]
            pairLower := ![(1553/3520 : ℚ), (21/32 : ℚ), (523/864 : ℚ)]
            pairUpper := ![(821/1296 : ℚ), (1027/1388 : ℚ), (10955/13824 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1503557213237/5000000000000 : ℚ),(120284577059/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234637678583/500000000000 : ℚ),(4692753571661/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(27443389387/250000000000 : ℚ),(1097735575481/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(161156368561/625000000000 : ℚ),(2578501896977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2915365566981/10000000000000 : ℚ),(1457682783491/5000000000000 : ℚ)⟩, ⟨(1108482006671/2500000000000 : ℚ),(886785605337/2000000000000 : ℚ)⟩, ⟨(2668163123951/5000000000000 : ℚ),(5336326247903/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-41173150532623/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (20193729554823/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4203295317091779/13706750000000000 : ℚ), (-3014081719507323/4645000000000000 : ℚ), (-16590720842971879/25870000000000000 : ℚ)]
            pairSlope := ![(320019458903001/342668750000000 : ℚ), (85193306065551/58062500000000 : ℚ), (149041808217/101054687500 : ℚ)]
            pairLower := ![(1553/3520 : ℚ), (21/32 : ℚ), (523/864 : ℚ)]
            pairUpper := ![(821/1296 : ℚ), (1027/1388 : ℚ), (10955/13824 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2940939323757/10000000000000 : ℚ),(1470469661879/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1147370997433/2500000000000 : ℚ),(4589483989733/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(263432399291/2500000000000 : ℚ),(210745919433/2000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1257294040141/5000000000000 : ℚ),(2514588080283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2849573923219/10000000000000 : ℚ),(142478696161/500000000000 : ℚ)⟩, ⟨(873529716397/2000000000000 : ℚ),(2183824290993/5000000000000 : ℚ)⟩, ⟨(2637310782891/5000000000000 : ℚ),(5274621565783/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-126496030608789/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (289754056992663/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-932206395524972489/2182426000000000000 : ℚ), (-13097205085049613/17290000000000000 : ℚ), (-2153056544793131/2870000000000000 : ℚ)]
            pairSlope := ![(1963798149755277/1705020312500000 : ℚ), (439495629887441/270156250000000 : ℚ), (73116630175329/44843750000000 : ℚ)]
            pairLower := ![(40067/77440 : ℚ), (45/64 : ℚ), (1139/1728 : ℚ)]
            pairUpper := ![(56/81 : ℚ), (271/347 : ℚ), (713/864 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(930117872123/2500000000000 : ℚ),(3720471488493/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2682907935117/5000000000000 : ℚ),(1073163174047/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(421947102891/2500000000000 : ℚ),(337557682313/2000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩, ⟨(649046717261/2000000000000 : ℚ),(1622616793153/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1845729809167/5000000000000 : ℚ),(738291923667/2000000000000 : ℚ)⟩, ⟨(513011975781/1000000000000 : ℚ),(5130119757811/10000000000000 : ℚ)⟩, ⟨(1488314231533/2500000000000 : ℚ),(5953256926133/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-10228315667393/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (927249364173/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4679187916214414359/10912130000000000000 : ℚ), (-13282932615730803/17290000000000000 : ℚ), (-272961070673619/358750000000000 : ℚ)]
            pairSlope := ![(609767040814767/532818847656250 : ℚ), (220515748035649/135078125000000 : ℚ), (73387394319123/44843750000000 : ℚ)]
            pairLower := ![(40067/77440 : ℚ), (45/64 : ℚ), (1139/1728 : ℚ)]
            pairUpper := ![(56/81 : ℚ), (271/347 : ℚ), (713/864 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(365296988121/1000000000000 : ℚ),(3652969881211/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5268462296437/10000000000000 : ℚ),(2634231148219/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408271517883/2500000000000 : ℚ),(1633086071533/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(794575134339/2500000000000 : ℚ),(3178300537357/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(905989743219/2500000000000 : ℚ),(3623958972877/10000000000000 : ℚ)⟩, ⟨(1266775055379/2500000000000 : ℚ),(5067100221517/10000000000000 : ℚ)⟩, ⟨(1179270435761/2000000000000 : ℚ),(2948176089403/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11111Data) reserveBounds (by decide +kernel)

private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell11110Proof cell11111Proof

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![0,1,1/2,1/2] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![0,1,1/2,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![0,1,1/2,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(19/100:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(37/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta19FacesFirstPart000
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![0,1,1/2,1/2] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfEta19FacesFirstPart000.checkedPacket

#print axioms solution
