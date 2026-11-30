-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p016
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T01:22:05.165108+00:00
-- url     : https://prove2.me/submissions/17cade9e-dce8-43ec-964b-c183062f6b94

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
namespace HlawkaHalfMinSixRelativeFace0Part010
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 1 (1/2 : ℚ)) 3 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (3/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-1/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (-1/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-95577345349889/200000000000000 : ℚ), (-127457388807039/200000000000000 : ℚ), (-17/10 : ℚ), (-108828514382227/200000000000000 : ℚ)]
        slope := ![(-48575780224857/40000000000000 : ℚ), (291138622417017/200000000000000 : ℚ), (27/10 : ℚ), (10542732090489/8000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-805520152495467/6565000000000000 : ℚ), (-2902320379857029/7935000000000000 : ℚ), (-6946471784167039/7970000000000000 : ℚ)]
        pairSlope := ![(14187572568471/20515625000000 : ℚ), (8710871339651837/7935000000000000 : ℚ), (226184626182603/124531250000000 : ℚ)]
        pairLower := ![(23/118 : ℚ), (35/83 : ℚ), (247/376 : ℚ)]
        pairUpper := ![(1097/1632 : ℚ), (44/59 : ℚ), (59/64 : ℚ)]
        anchorPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(3748746729617/10000000000000 : ℚ),(1874373364809/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3200838658299/10000000000000 : ℚ),(32008386583/100000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4497757428227/10000000000000 : ℚ),(1124439357057/2500000000000 : ℚ)⟩, ⟨(1078291194137/2000000000000 : ℚ),(2695727985343/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4880894486337/10000000000000 : ℚ),(2440447243169/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(120943835561/10000000000000 : ℚ),(60471917781/5000000000000 : ℚ)⟩, ⟨(194313451491/2000000000000 : ℚ),(60722953591/625000000000 : ℚ)⟩, ⟨(803923272651/2500000000000 : ℚ),(643138618121/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3421475838861/10000000000000 : ℚ),(1710737919431/5000000000000 : ℚ)⟩, ⟨(4529203091497/10000000000000 : ℚ),(2264601545749/5000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
      { offset := ![(-38441301526709/80000000000000 : ℚ), (-51537475033237/80000000000000 : ℚ), (-7/4 : ℚ), (-43876304065717/80000000000000 : ℚ)]
        slope := ![(-96652415267089/80000000000000 : ℚ), (116476348068641/80000000000000 : ℚ), (11/4 : ℚ), (105138146950419/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-4287549786587329/35350000000000000 : ℚ), (-1939463807024331/5290000000000000 : ℚ), (-3533737862460319/3985000000000000 : ℚ)]
        pairSlope := ![(187642520531103/276171875000000 : ℚ), (1153322988735713/1058000000000000 : ℚ), (56948837095987/31132812500000 : ℚ)]
        pairLower := ![(23/118 : ℚ), (35/83 : ℚ), (247/376 : ℚ)]
        pairUpper := ![(1097/1632 : ℚ), (44/59 : ℚ), (59/64 : ℚ)]
        anchorPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1840624108329/5000000000000 : ℚ),(3681248216659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1567010859489/5000000000000 : ℚ),(3134021718979/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4393291603049/10000000000000 : ℚ),(87865832061/200000000000 : ℚ)⟩, ⟨(1058875891533/2000000000000 : ℚ),(2647189728833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1194751669891/2500000000000 : ℚ),(955801335913/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(6965560141/625000000000 : ℚ),(111448962257/10000000000000 : ℚ)⟩, ⟨(186102566997/2000000000000 : ℚ),(465256417493/5000000000000 : ℚ)⟩, ⟨(3148836043017/10000000000000 : ℚ),(1574418021509/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(167709554587/500000000000 : ℚ),(3354191091741/10000000000000 : ℚ)⟩, ⟨(111581407923/250000000000 : ℚ),(4463256316921/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-95577345349889/200000000000000 : ℚ), (-254622142375259/200000000000000 : ℚ), (-17/10 : ℚ), (-163573711036509/200000000000000 : ℚ)]
        slope := ![(-48575780224857/40000000000000 : ℚ), (450114641457147/200000000000000 : ℚ), (27/10 : ℚ), (340658509756059/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-3696199440234873/9866000000000000 : ℚ), (-2902320379857029/7935000000000000 : ℚ), (-106608852882641/80625000000000 : ℚ)]
        pairSlope := ![(7128420974166423/6166250000000000 : ℚ), (8710871339651837/7935000000000000 : ℚ), (187233852882641/80625000000000 : ℚ)]
        pairLower := ![(93/236 : ℚ), (35/83 : ℚ), (623/752 : ℚ)]
        pairUpper := ![(41/51 : ℚ), (44/59 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(300686968817/625000000000 : ℚ),(4810991501073/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4497757428227/10000000000000 : ℚ),(1124439357057/2500000000000 : ℚ)⟩, ⟨(104193204041/125000000000 : ℚ),(8335456323281/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98570170647/156250000000 : ℚ),(6308490921409/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(25286666149/312500000000 : ℚ),(809173316769/10000000000000 : ℚ)⟩, ⟨(194313451491/2000000000000 : ℚ),(60722953591/625000000000 : ℚ)⟩, ⟨(23501175791/39062500000 : ℚ),(6016301002497/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2773619883431/5000000000000 : ℚ),(5547239766863/10000000000000 : ℚ)⟩, ⟨(4529203091497/10000000000000 : ℚ),(2264601545749/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-38441301526709/80000000000000 : ℚ), (-104284480044721/80000000000000 : ℚ), (-7/4 : ℚ), (-66447413540841/80000000000000 : ℚ)]
        slope := ![(-96652415267089/80000000000000 : ℚ), (182400680624767/80000000000000 : ℚ), (11/4 : ℚ), (136918968478743/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-18551639512015761/49330000000000000 : ℚ), (-1939463807024331/5290000000000000 : ℚ), (-18209509918837/13437500000000 : ℚ)]
        pairSlope := ![(7093225597409109/6166250000000000 : ℚ), (1153322988735713/1058000000000000 : ℚ), (31647009918837/13437500000000 : ℚ)]
        pairLower := ![(93/236 : ℚ), (35/83 : ℚ), (623/752 : ℚ)]
        pairUpper := ![(41/51 : ℚ), (44/59 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(593280478043/1250000000000 : ℚ),(949248764869/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4393291603049/10000000000000 : ℚ),(87865832061/200000000000 : ℚ)⟩, ⟨(4145470014199/5000000000000 : ℚ),(8290940028399/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3111794738153/5000000000000 : ℚ),(6223589476307/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(48272536289/625000000000 : ℚ),(1235776929/16000000000 : ℚ)⟩, ⟨(186102566997/2000000000000 : ℚ),(465256417493/5000000000000 : ℚ)⟩, ⟨(5959956180573/10000000000000 : ℚ),(2979978090287/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2743516813213/5000000000000 : ℚ),(5487033626427/10000000000000 : ℚ)⟩, ⟨(111581407923/250000000000 : ℚ),(4463256316921/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (5/8 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (5/8 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (1/8 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-195931055634117/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (381659225900481/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-95928103875814259/178154000000000000 : ℚ), (-1544057061177433/1906000000000000 : ℚ), (-112659468270033/87109375000000 : ℚ)]
        pairSlope := ![(77289249543775289/55673125000000000 : ℚ), (2027680897671097/1191250000000000 : ℚ), (199768843270033/87109375000000 : ℚ)]
        pairLower := ![(469/944 : ℚ), (47/67 : ℚ), (4901/6016 : ℚ)]
        pairUpper := ![(229/271 : ℚ), (97/118 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1440669526721/2500000000000 : ℚ),(1152535621377/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7067763442601/10000000000000 : ℚ),(3533881721301/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1512663371351/10000000000000 : ℚ),(189082921419/1250000000000 : ℚ)⟩, ⟨(1919695087233/5000000000000 : ℚ),(3839390174467/10000000000000 : ℚ)⟩, ⟨(17967497123/31250000000 : ℚ),(5749599079361/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1586641193763/2500000000000 : ℚ),(6346564775053/10000000000000 : ℚ)⟩, ⟨(2945589798931/5000000000000 : ℚ),(5891179597863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-79858199598769/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (153911759818223/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-7564324861699797/13918281250000000 : ℚ), (-1568027534006383/1906000000000000 : ℚ), (-57707483679317/43554687500000 : ℚ)]
        pairSlope := ![(77269741200796171/55673125000000000 : ℚ), (8150325562840751/4765000000000000 : ℚ), (101262171179317/43554687500000 : ℚ)]
        pairLower := ![(469/944 : ℚ), (47/67 : ℚ), (4901/6016 : ℚ)]
        pairUpper := ![(229/271 : ℚ), (97/118 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1426039278549/2500000000000 : ℚ),(5704157114197/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3497994541323/5000000000000 : ℚ),(6995989082647/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(91291921993/625000000000 : ℚ),(1460670751889/10000000000000 : ℚ)⟩, ⟨(1885964033569/5000000000000 : ℚ),(3771928067139/10000000000000 : ℚ)⟩, ⟨(5690971439177/10000000000000 : ℚ),(2845485719589/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(6293352045327/10000000000000 : ℚ),(393334502833/625000000000 : ℚ)⟩, ⟨(1166747139501/2000000000000 : ℚ),(2916867848753/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-14708689346283/200000000000000 : ℚ), (-234236268512713/200000000000000 : ℚ), (-17/10 : ℚ), (-45210140180559/40000000000000 : ℚ)]
          slope := ![(74754750559617/200000000000000 : ℚ), (427074937472871/200000000000000 : ℚ), (27/10 : ℚ), (417616249997853/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-64868422670656089/83530000000000000 : ℚ), (-42929441991323/40000000000000 : ℚ), (-16013048122967617/11850000000000000 : ℚ)]
          pairSlope := ![(68392117463043/40786132812500 : ℚ), (4299511085010789/2120000000000000 : ℚ), (108425679880379/46289062500000 : ℚ)]
          pairLower := ![(1223/1888 : ℚ), (53/67 : ℚ), (10471/12032 : ℚ)]
          pairUpper := ![(3729/4336 : ℚ), (53/59 : ℚ), (31/32 : ℚ)]
          anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6648550026551/10000000000000 : ℚ),(831068753319/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(3954397569193/5000000000000 : ℚ),(7908795138387/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7733634259219/10000000000000 : ℚ),(386681712961/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1548160795267/5000000000000 : ℚ),(619264318107/2000000000000 : ℚ)⟩, ⟨(531059131191/1000000000000 : ℚ),(5310591311911/10000000000000 : ℚ)⟩, ⟨(6871568942417/10000000000000 : ℚ),(3435784471209/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3327579199459/5000000000000 : ℚ),(6655158398919/10000000000000 : ℚ)⟩, ⟨(467869175721/625000000000 : ℚ),(7485906811537/10000000000000 : ℚ)⟩, ⟨(4589249150787/5000000000000 : ℚ),(367139932063/400000000000 : ℚ)⟩] }
        { offset := ![(-5714333660711/80000000000000 : ℚ), (-95786985192371/80000000000000 : ℚ), (-7/4 : ℚ), (-18475752585309/16000000000000 : ℚ)]
          slope := ![(5746986995893/16000000000000 : ℚ), (172797021333563/80000000000000 : ℚ), (11/4 : ℚ), (33771742677893/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-855980194927388413/1085890000000000000 : ℚ), (-43821316740851/40000000000000 : ℚ), (-16415176108584791/11850000000000000 : ℚ)]
          pairSlope := ![(57166111377311293/33934062500000000 : ℚ), (4342683654829761/2120000000000000 : ℚ), (109977598888957/46289062500000 : ℚ)]
          pairLower := ![(1223/1888 : ℚ), (53/67 : ℚ), (10471/12032 : ℚ)]
          pairUpper := ![(3729/4336 : ℚ), (53/59 : ℚ), (31/32 : ℚ)]
          anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(329924153309/500000000000 : ℚ),(6598483066181/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(981801257577/1250000000000 : ℚ),(7854410060617/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7675396063157/10000000000000 : ℚ),(3837698031579/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3029823183971/10000000000000 : ℚ),(757455795993/2500000000000 : ℚ)⟩, ⟨(5248714302957/10000000000000 : ℚ),(2624357151479/5000000000000 : ℚ)⟩, ⟨(272959627157/400000000000 : ℚ),(3411995339463/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1651290797827/2500000000000 : ℚ),(6605163191309/10000000000000 : ℚ)⟩, ⟨(7445872742031/10000000000000 : ℚ),(465367046377/625000000000 : ℚ)⟩, ⟨(286373112233/312500000000 : ℚ),(9163939591457/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-14708689346283/200000000000000 : ℚ), (-301980874526289/200000000000000 : ℚ), (-17/10 : ℚ), (-256852421145369/200000000000000 : ℚ)]
          slope := ![(74754750559617/200000000000000 : ℚ), (100230098666283/40000000000000 : ℚ), (27/10 : ℚ), (452593028106063/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-224293462442314757/225808750000000000 : ℚ), (-42929441991323/40000000000000 : ℚ), (-47360218011217/30488281250000 : ℚ)]
          pairSlope := ![(27435186401319541/14113046875000000 : ℚ), (4299511085010789/2120000000000000 : ℚ), (77848499261217/30488281250000 : ℚ)]
          pairLower := ![(2775/3776 : ℚ), (53/67 : ℚ), (22503/24064 : ℚ)]
          pairUpper := ![(247/271 : ℚ), (53/59 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4440895213621/5000000000000 : ℚ),(8881790427243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3777241487431/5000000000000 : ℚ),(7554482974863/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(4640282345661/5000000000000 : ℚ),(9280564691323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4190676186167/5000000000000 : ℚ),(1676270474467/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4353351203301/10000000000000 : ℚ),(2176675601651/5000000000000 : ℚ)⟩, ⟨(531059131191/1000000000000 : ℚ),(5310591311911/10000000000000 : ℚ)⟩, ⟨(521478059493/625000000000 : ℚ),(8343648951889/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7785108836839/10000000000000 : ℚ),(194627720921/250000000000 : ℚ)⟩, ⟨(467869175721/625000000000 : ℚ),(7485906811537/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-5714333660711/80000000000000 : ℚ), (-24814461714271/16000000000000 : ℚ), (-7/4 : ℚ), (-21042983297859/16000000000000 : ℚ)]
          slope := ![(5746986995893/16000000000000 : ℚ), (40744912062613/16000000000000 : ℚ), (11/4 : ℚ), (183434623642369/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1829317281019291329/1806470000000000000 : ℚ), (-43821316740851/40000000000000 : ℚ), (-48673062525781/30488281250000 : ℚ)]
          pairSlope := ![(11071667710012199/5645218750000000 : ℚ), (4342683654829761/2120000000000000 : ℚ), (79161343775781/30488281250000 : ℚ)]
          pairLower := ![(2775/3776 : ℚ), (53/67 : ℚ), (22503/24064 : ℚ)]
          pairUpper := ![(247/271 : ℚ), (53/59 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1772461551019/2000000000000 : ℚ),(1107788469387/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1503070235561/2000000000000 : ℚ),(3757675588903/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(9260207286957/10000000000000 : ℚ),(4630103643479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8337937438289/10000000000000 : ℚ),(833793743829/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4286820067217/10000000000000 : ℚ),(2143410033609/5000000000000 : ℚ)⟩, ⟨(5248714302957/10000000000000 : ℚ),(2624357151479/5000000000000 : ℚ)⟩, ⟨(2078929022469/2500000000000 : ℚ),(8315716089877/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(968637067709/1250000000000 : ℚ),(7749096541673/10000000000000 : ℚ)⟩, ⟨(7445872742031/10000000000000 : ℚ),(465367046377/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 2 (1/8 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-231411022726411/200000000000000 : ℚ), (-17/10 : ℚ), (-37779777157993/40000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (423824321432079/200000000000000 : ℚ), (27/10 : ℚ), (372976181693937/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-222580643098677889/377365000000000000 : ℚ), (-108573400260401/160000000000000 : ℚ), (-24851232567713/20156250000000 : ℚ)]
        pairSlope := ![(8618673945259647/5896328125000000 : ℚ), (12967371703815459/8480000000000000 : ℚ), (45007482567713/20156250000000 : ℚ)]
        pairLower := ![(2261/4336 : ℚ), (53/83 : ℚ), (2363/3008 : ℚ)]
        pairUpper := ![(44/51 : ℚ), (53/67 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(694481197757/1250000000000 : ℚ),(5555849582057/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(3924299272519/5000000000000 : ℚ),(7848598545039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1381393265533/2000000000000 : ℚ),(3453483163833/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(344746984001/2000000000000 : ℚ),(861867460003/5000000000000 : ℚ)⟩, ⟨(2978749610091/10000000000000 : ℚ),(744687402523/2500000000000 : ℚ)⟩, ⟨(1302992484901/2500000000000 : ℚ),(1042393987921/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(6712476079261/10000000000000 : ℚ),(3356238039631/5000000000000 : ℚ)⟩, ⟨(531059131191/1000000000000 : ℚ),(5310591311911/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-18922077045303/16000000000000 : ℚ), (-7/4 : ℚ), (-15387981927981/16000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (171443272070653/80000000000000 : ℚ), (11/4 : ℚ), (150308373959557/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1757824380403043/2948164062500000 : ℚ), (-2198215967603/3200000000000 : ℚ), (-15899300541623/12597656250000 : ℚ)]
        pairSlope := ![(69030225493685061/47170625000000000 : ℚ), (6495322612120513/4240000000000000 : ℚ), (28496956791623/12597656250000 : ℚ)]
        pairLower := ![(2261/4336 : ℚ), (53/83 : ℚ), (2363/3008 : ℚ)]
        pairUpper := ![(44/51 : ℚ), (53/67 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274785391571/500000000000 : ℚ),(5495707831421/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(7792876003211/10000000000000 : ℚ),(1948219000803/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6832198816343/10000000000000 : ℚ),(854024852043/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(166851856879/1000000000000 : ℚ),(1668518568791/10000000000000 : ℚ)⟩, ⟨(2912687468891/10000000000000 : ℚ),(728171867223/2500000000000 : ℚ)⟩, ⟨(5149454163127/10000000000000 : ℚ),(643681770391/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(6663108359231/10000000000000 : ℚ),(104111068113/156250000000 : ℚ)⟩, ⟨(5248714302957/10000000000000 : ℚ),(2624357151479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-14708689346283/200000000000000 : ℚ), (-234236268512713/200000000000000 : ℚ), (-17/10 : ℚ), (-218575507062963/200000000000000 : ℚ)]
          slope := ![(74754750559617/200000000000000 : ℚ), (427074937472871/200000000000000 : ℚ), (27/10 : ℚ), (408866990280723/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-367527091728486757/450805000000000000 : ℚ), (-7190938347556589/7430000000000000 : ℚ), (-4415315498112053/3400000000000000 : ℚ)]
          pairSlope := ![(48623838161319369/28175312500000000 : ℚ), (7075806805678993/3715000000000000 : ℚ), (60732968612427/26562500000000 : ℚ)]
          pairLower := ![(5767/8672 : ℚ), (62/83 : ℚ), (5113/6016 : ℚ)]
          pairUpper := ![(709/816 : ℚ), (59/67 : ℚ), (5793/6016 : ℚ)]
          anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6428691384203/10000000000000 : ℚ),(1607172846051/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(3954397569193/5000000000000 : ℚ),(7908795138387/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1892902732781/2500000000000 : ℚ),(60572887449/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1661930454779/5000000000000 : ℚ),(3323860909559/10000000000000 : ℚ)⟩, ⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(6446047565961/10000000000000 : ℚ),(3223023782981/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6841973792947/10000000000000 : ℚ),(1710493448237/2500000000000 : ℚ)⟩, ⟨(709411891653/1000000000000 : ℚ),(7094118916531/10000000000000 : ℚ)⟩, ⟨(9030429209043/10000000000000 : ℚ),(2257607302261/2500000000000 : ℚ)⟩] }
        { offset := ![(-5714333660711/80000000000000 : ℚ), (-95786985192371/80000000000000 : ℚ), (-7/4 : ℚ), (-89268313015851/80000000000000 : ℚ)]
          slope := ![(5746986995893/16000000000000 : ℚ), (172797021333563/80000000000000 : ℚ), (11/4 : ℚ), (165218123312451/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-746750528521021497/901610000000000000 : ℚ), (-3663374976578891/3715000000000000 : ℚ), (-9045937565507929/6800000000000000 : ℚ)]
          pairSlope := ![(9777825996569559/5635062500000000 : ℚ), (14267905857575997/7430000000000000 : ℚ), (123118767416911/53125000000000 : ℚ)]
          pairLower := ![(5767/8672 : ℚ), (62/83 : ℚ), (5113/6016 : ℚ)]
          pairUpper := ![(709/816 : ℚ), (59/67 : ℚ), (5793/6016 : ℚ)]
          anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6376308072559/10000000000000 : ℚ),(79703850907/125000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(981801257577/1250000000000 : ℚ),(7854410060617/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(375495734801/500000000000 : ℚ),(7509914696021/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3256749657137/10000000000000 : ℚ),(1628374828569/5000000000000 : ℚ)⟩, ⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(6393842059567/10000000000000 : ℚ),(399615128723/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(212314293001/312500000000 : ℚ),(6794057376033/10000000000000 : ℚ)⟩, ⟨(881144911551/1250000000000 : ℚ),(7049159292409/10000000000000 : ℚ)⟩, ⟨(112667378781/125000000000 : ℚ),(9013390302481/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-14708689346283/200000000000000 : ℚ), (-301980874526289/200000000000000 : ℚ), (-17/10 : ℚ), (-254132489933897/200000000000000 : ℚ)]
          slope := ![(74754750559617/200000000000000 : ℚ), (100230098666283/40000000000000 : ℚ), (27/10 : ℚ), (89913888548451/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-769839183490774137/736615000000000000 : ℚ), (-7190938347556589/7430000000000000 : ℚ), (-53996368887229/35273437500000 : ℚ)]
          pairSlope := ![(11534960086018803/5754804687500000 : ℚ), (7075806805678993/3715000000000000 : ℚ), (89269806387229/35273437500000 : ℚ)]
          pairLower := ![(13095/17344 : ℚ), (62/83 : ℚ), (11129/12032 : ℚ)]
          pairUpper := ![(47/51 : ℚ), (59/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4440895213621/5000000000000 : ℚ),(8881790427243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3737242499027/5000000000000 : ℚ),(1494896999611/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(4640282345661/5000000000000 : ℚ),(9280564691323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4162680025391/5000000000000 : ℚ),(8325360050783/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4682543734541/10000000000000 : ℚ),(2341271867271/5000000000000 : ℚ)⟩, ⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(2025160604323/2500000000000 : ℚ),(8100642417293/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8020930272713/10000000000000 : ℚ),(4010465136357/5000000000000 : ℚ)⟩, ⟨(709411891653/1000000000000 : ℚ),(7094118916531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-5714333660711/80000000000000 : ℚ), (-24814461714271/16000000000000 : ℚ), (-7/4 : ℚ), (-104080225076937/80000000000000 : ℚ)]
          slope := ![(5746986995893/16000000000000 : ℚ), (40744912062613/16000000000000 : ℚ), (11/4 : ℚ), (36434650986393/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1571104324187458861/1473230000000000000 : ℚ), (-3663374976578891/3715000000000000 : ℚ), (-27739308989887/17636718750000 : ℚ)]
          pairSlope := ![(46591006962800493/23019218750000000 : ℚ), (14267905857575997/7430000000000000 : ℚ), (45376027739887/17636718750000 : ℚ)]
          pairLower := ![(13095/17344 : ℚ), (62/83 : ℚ), (11129/12032 : ℚ)]
          pairUpper := ![(47/51 : ℚ), (59/67 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1772461551019/2000000000000 : ℚ),(1107788469387/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(929287723901/1250000000000 : ℚ),(7434301791209/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(9260207286957/10000000000000 : ℚ),(4630103643479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8280602496907/10000000000000 : ℚ),(2070150624227/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4617210283287/10000000000000 : ℚ),(577151285411/1250000000000 : ℚ)⟩, ⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(8069105202557/10000000000000 : ℚ),(4034552601279/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(199706009493/250000000000 : ℚ),(7988240379721/10000000000000 : ℚ)⟩, ⟨(881144911551/1250000000000 : ℚ),(7049159292409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-1/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (7/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (7/8 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-110796263166251/200000000000000 : ℚ), (-17/10 : ℚ), (-14208438910637/40000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (266558917857561/200000000000000 : ℚ), (27/10 : ℚ), (201497282016921/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-9263665749864339/59770000000000000 : ℚ), (0 : ℚ), (-23193521876228697/35710000000000000 : ℚ)]
        pairSlope := ![(644312878876133/933906250000000 : ℚ), (74792745184131/220000000000000 : ℚ), (26668594506283/17436523437500 : ℚ)]
        pairLower := ![(9/34 : ℚ), (0 : ℚ), (53/94 : ℚ)]
        pairUpper := ![(1851/3008 : ℚ), (44/83 : ℚ), (10355/12032 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(651742724507/2000000000000 : ℚ),(407339202817/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1044738155193/5000000000000 : ℚ),(2089476310387/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(4936276256621/10000000000000 : ℚ),(2468138128311/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3731431148461/10000000000000 : ℚ),(1865715574231/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(69087854837/2500000000000 : ℚ),(276351419349/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(106431368787/500000000000 : ℚ),(2128627375741/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2695548711749/10000000000000 : ℚ),(10782194847/40000000000 : ℚ)⟩, ⟨(1802234823713/10000000000000 : ℚ),(901117411857/5000000000000 : ℚ)⟩, ⟨(1666990652713/2500000000000 : ℚ),(6667962610853/10000000000000 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-8936893127489/16000000000000 : ℚ), (-7/4 : ℚ), (-28416696460891/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (106366403410817/80000000000000 : ℚ), (11/4 : ℚ), (79745505308623/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1831664880671847/11954000000000000 : ℚ), (0 : ℚ), (-2347784398319083/3571000000000000 : ℚ)]
        pairSlope := ![(947738903242741/1400859375000000 : ℚ), (2634786983089/8000000000000 : ℚ), (213831178626703/139492187500000 : ℚ)]
        pairLower := ![(9/34 : ℚ), (0 : ℚ), (53/94 : ℚ)]
        pairUpper := ![(1851/3008 : ℚ), (44/83 : ℚ), (10355/12032 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2029764032919/10000000000000 : ℚ),(50744100823/250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(4834836518673/10000000000000 : ℚ),(2417418259337/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1812397847923/5000000000000 : ℚ),(3624795695847/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(64645736513/2500000000000 : ℚ),(258582946053/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(413701446753/2000000000000 : ℚ),(1034253616883/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(263089559497/1000000000000 : ℚ),(2630895594971/10000000000000 : ℚ)⟩, ⟨(436485795391/2500000000000 : ℚ),(349188636313/2000000000000 : ℚ)⟩, ⟨(3309053389507/5000000000000 : ℚ),(1323621355803/2000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-36485447045997/200000000000000 : ℚ), (-29122814504233/40000000000000 : ℚ), (-17/10 : ℚ), (-106699354207643/200000000000000 : ℚ)]
        slope := ![(-26490274157727/40000000000000 : ℚ), (316604111124843/200000000000000 : ℚ), (27/10 : ℚ), (260309719442133/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-8162652548078789/25700000000000000 : ℚ), (-162336346436031/1497500000000000 : ℚ), (-12114668325705179/14870000000000000 : ℚ)]
        pairSlope := ![(2413919921786501/2409375000000000 : ℚ), (238195945025597/374375000000000 : ℚ), (100906558483339/58085937500000 : ℚ)]
        pairLower := ![(219/544 : ℚ), (3/16 : ℚ), (971/1504 : ℚ)]
        pairUpper := ![(1059/1504 : ℚ), (53/83 : ℚ), (5371/6016 : ℚ)]
        anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3138216300223/10000000000000 : ℚ),(49034629691/156250000000 : ℚ)⟩]
        anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(732879886863/1250000000000 : ℚ),(1172607818981/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4820550360039/10000000000000 : ℚ),(120513759001/250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(857199839163/10000000000000 : ℚ),(214299959791/2500000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(61369524529/200000000000 : ℚ),(3068476226451/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1939188105931/5000000000000 : ℚ),(3878376211863/10000000000000 : ℚ)⟩, ⟨(2978749610091/10000000000000 : ℚ),(744687402523/2500000000000 : ℚ)⟩, ⟨(1840593083031/2500000000000 : ℚ),(58898978657/80000000000 : ℚ)⟩] }
      { offset := ![(-14415101125373/80000000000000 : ℚ), (-59024531559949/80000000000000 : ℚ), (-7/4 : ℚ), (-43002155172729/80000000000000 : ℚ)]
        slope := ![(-51776689756363/80000000000000 : ℚ), (126977143523879/80000000000000 : ℚ), (11/4 : ℚ), (103800302121593/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-8160065374548981/25700000000000000 : ℚ), (-160077981146159/1497500000000000 : ℚ), (-12309627451150201/14870000000000000 : ℚ)]
        pairSlope := ![(796833577255303/803125000000000 : ℚ), (14589915435689/23398437500000 : ℚ), (202977448679057/116171875000000 : ℚ)]
        pairLower := ![(219/544 : ℚ), (3/16 : ℚ), (971/1504 : ℚ)]
        pairUpper := ![(1059/1504 : ℚ), (53/83 : ℚ), (5371/6016 : ℚ)]
        anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(191973907021/625000000000 : ℚ),(3071582512337/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2885844170997/5000000000000 : ℚ),(1154337668399/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4718195550981/10000000000000 : ℚ),(2359097775491/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(819076265771/10000000000000 : ℚ),(204769066443/2500000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(750518395117/2500000000000 : ℚ),(3002073580469/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1905471006331/5000000000000 : ℚ),(3810942012663/10000000000000 : ℚ)⟩, ⟨(2912687468891/10000000000000 : ℚ),(728171867223/2500000000000 : ℚ)⟩, ⟨(7320742701299/10000000000000 : ℚ),(73207427013/100000000000 : ℚ)⟩] }
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.cell
      { offset := ![(-95577345349889/200000000000000 : ℚ), (-254622142375259/200000000000000 : ℚ), (-17/10 : ℚ), (-156392652524819/200000000000000 : ℚ)]
        slope := ![(-48575780224857/40000000000000 : ℚ), (450114641457147/200000000000000 : ℚ), (27/10 : ℚ), (66232820172897/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-1489136694602231/3030875000000000 : ℚ), (-1114306951065063/6730000000000000 : ℚ), (-58304207950417/45781250000000 : ℚ)]
        pairSlope := ![(19941279001910343/15154375000000000 : ℚ), (4884480215255269/6730000000000000 : ℚ), (104085457950417/45781250000000 : ℚ)]
        pairLower := ![(97/204 : ℚ), (35/131 : ℚ), (1211/1504 : ℚ)]
        pairUpper := ![(281/341 : ℚ), (53/83 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4599783897787/10000000000000 : ℚ),(1149945974447/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4497757428227/10000000000000 : ℚ),(1124439357057/2500000000000 : ℚ)⟩, ⟨(104193204041/125000000000 : ℚ),(8335456323281/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6132668534527/10000000000000 : ℚ),(23955736463/39062500000 : ℚ)⟩]
        lowerPowers := ![⟨(1343637853531/10000000000000 : ℚ),(335909463383/2500000000000 : ℚ)⟩, ⟨(283368271773/10000000000000 : ℚ),(141684135887/5000000000000 : ℚ)⟩, ⟨(5570831576577/10000000000000 : ℚ),(2785415788289/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5930212289023/10000000000000 : ℚ),(11582445877/19531250000 : ℚ)⟩, ⟨(2978749610091/10000000000000 : ℚ),(744687402523/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-38441301526709/80000000000000 : ℚ), (-104284480044721/80000000000000 : ℚ), (-7/4 : ℚ), (-63477506861899/80000000000000 : ℚ)]
        slope := ![(-96652415267089/80000000000000 : ℚ), (182400680624767/80000000000000 : ℚ), (11/4 : ℚ), (26598464461789/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-3001311067375499/6061750000000000 : ℚ), (-275815629058471/1682500000000000 : ℚ), (-29857446044569/22890625000000 : ℚ)]
        pairSlope := ![(79624605311925927/60617500000000000 : ℚ), (23987792280401/33650000000000 : ℚ), (52748071044569/22890625000000 : ℚ)]
        pairLower := ![(97/204 : ℚ), (35/131 : ℚ), (1211/1504 : ℚ)]
        pairUpper := ![(281/341 : ℚ), (53/83 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4534107632991/10000000000000 : ℚ),(141690863531/312500000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4393291603049/10000000000000 : ℚ),(87865832061/200000000000 : ℚ)⟩, ⟨(4145470014199/5000000000000 : ℚ),(8290940028399/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6045105559497/10000000000000 : ℚ),(3022552779749/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(647305523873/5000000000000 : ℚ),(1294611047747/10000000000000 : ℚ)⟩, ⟨(265271784491/10000000000000 : ℚ),(66317946123/2500000000000 : ℚ)⟩, ⟨(5510802464291/10000000000000 : ℚ),(1377700616073/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(5873105976843/10000000000000 : ℚ),(1468276494211/2500000000000 : ℚ)⟩, ⟨(2912687468891/10000000000000 : ℚ),(728171867223/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-245754130032537/200000000000000 : ℚ), (-17/10 : ℚ), (-27162185933773/40000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (440179462758429/200000000000000 : ℚ), (27/10 : ℚ), (303011091604449/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4630449546003799/9260000000000000 : ℚ), (0 : ℚ), (-5024164860703/4100000000000 : ℚ)]
          pairSlope := ![(3019802560956951/2315000000000000 : ℚ), (28452711085599/132500000000000 : ℚ), (9124164860703/4100000000000 : ℚ)]
          pairLower := ![(687/1364 : ℚ), (0 : ℚ), (147/188 : ℚ)]
          pairUpper := ![(149/188 : ℚ), (53/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3614031324007/5000000000000 : ℚ),(1445612529603/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1997219553953/5000000000000 : ℚ),(3994439107907/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(8151471532563/10000000000000 : ℚ),(2037867883141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5611316511193/10000000000000 : ℚ),(2805658255597/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(98098960977/625000000000 : ℚ),(1569583375633/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(2573360409387/5000000000000 : ℚ),(205868832751/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(1334494352973/2500000000000 : ℚ),(5337977411893/10000000000000 : ℚ)⟩, ⟨(173757014263/2000000000000 : ℚ),(217196267829/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-100586393834511/80000000000000 : ℚ), (-7/4 : ℚ), (-54979830004803/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (178257573969739/80000000000000 : ℚ), (11/4 : ℚ), (121368783490427/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-93305370578334301/185200000000000000 : ℚ), (0 : ℚ), (-12856132941681/10250000000000 : ℚ)]
          pairSlope := ![(60255308355813263/46300000000000000 : ℚ), (54388098866999/265000000000000 : ℚ), (23106132941681/10250000000000 : ℚ)]
          pairLower := ![(687/1364 : ℚ), (0 : ℚ), (147/188 : ℚ)]
          pairUpper := ![(149/188 : ℚ), (53/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(7184742416749/10000000000000 : ℚ),(28738969667/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3927130714627/10000000000000 : ℚ),(981782678657/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(253206781207/312500000000 : ℚ),(64820935989/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(689595360741/1250000000000 : ℚ),(5516762885929/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1516671439171/10000000000000 : ℚ),(379167859793/2500000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(5083801501769/10000000000000 : ℚ),(508380150177/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(32976774159/62500000000 : ℚ),(5276283865441/10000000000000 : ℚ)⟩, ⟨(830352654457/10000000000000 : ℚ),(415176327229/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-263688990434113/200000000000000 : ℚ), (-17/10 : ℚ), (-168748987683121/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (92028189945987/40000000000000 : ℚ), (27/10 : ℚ), (69481095836517/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-844636105892746309/1249835000000000000 : ℚ), (-628163763056463/7430000000000000 : ℚ), (-109130703506541/83281250000000 : ℚ)]
          pairSlope := ![(604702979320341/390573437500000 : ℚ), (118181756796047/232187500000000 : ℚ), (192411953506541/83281250000000 : ℚ)]
          pairLower := ![(13023/21824 : ℚ), (3/16 : ℚ), (2475/3008 : ℚ)]
          pairUpper := ![(79/94 : ℚ), (71/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(496320552009/1000000000000 : ℚ),(4963205520091/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(4260564349351/5000000000000 : ℚ),(8521128698703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6433434799677/10000000000000 : ℚ),(3216717399839/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(496166058729/2000000000000 : ℚ),(1240415146823/5000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(1476532162199/2500000000000 : ℚ),(5906128648797/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1250771386389/2000000000000 : ℚ),(3126928465973/5000000000000 : ℚ)⟩, ⟨(956610288803/5000000000000 : ℚ),(1913220577607/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-108067950178073/80000000000000 : ℚ), (-7/4 : ℚ), (-13717856588161/16000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (1492676138327/640000000000 : ℚ), (11/4 : ℚ), (139711306034817/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1710643877635025851/2499670000000000000 : ℚ), (-76927500629317/928750000000000 : ℚ), (-111824516833249/83281250000000 : ℚ)]
          pairSlope := ![(3030804891856269/1952867187500000 : ℚ), (57487418913149/116093750000000 : ℚ), (195105766833249/83281250000000 : ℚ)]
          pairLower := ![(13023/21824 : ℚ), (3/16 : ℚ), (2475/3008 : ℚ)]
          pairUpper := ![(79/94 : ℚ), (71/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(489923449577/1000000000000 : ℚ),(4899234495771/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(1060139302789/1250000000000 : ℚ),(8481114422313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6350513910673/10000000000000 : ℚ),(3175256955337/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1208804018783/5000000000000 : ℚ),(2417608037567/10000000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(365550841977/625000000000 : ℚ),(5848813471633/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3099865909253/5000000000000 : ℚ),(6199731818507/10000000000000 : ℚ)⟩, ⟨(1855514685479/10000000000000 : ℚ),(46387867137/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (1/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (1/8 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-37324709065077/40000000000000 : ℚ), (-17/10 : ℚ), (-156519757783697/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (370141160771529/200000000000000 : ℚ), (27/10 : ℚ), (331333538638941/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-26882493120222901/49965000000000000 : ℚ), (-11269979178025711/22290000000000000 : ℚ), (-2668282670472061/2533750000000000 : ℚ)]
          pairSlope := ![(3154416813394781/2342109375000000 : ℚ), (14331167378605877/11145000000000000 : ℚ), (159494508630657/79179687500000 : ℚ)]
          pairLower := ![(147/272 : ℚ), (71/131 : ℚ), (4551/6016 : ℚ)]
          pairUpper := ![(17085/21824 : ℚ), (62/83 : ℚ), (11129/12032 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2301761143877/5000000000000 : ℚ),(920704457551/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(6854465940213/10000000000000 : ℚ),(3427232970107/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6135806271091/10000000000000 : ℚ),(1533951567773/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1898544420877/10000000000000 : ℚ),(949272210439/5000000000000 : ℚ)⟩, ⟨(956610288803/5000000000000 : ℚ),(1913220577607/10000000000000 : ℚ)⟩, ⟨(4707142233661/10000000000000 : ℚ),(2353571116831/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1032684591623/2000000000000 : ℚ),(1290855739529/2500000000000 : ℚ)⟩, ⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(2025160604323/2500000000000 : ℚ),(8100642417293/10000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-75996090100837/80000000000000 : ℚ), (-7/4 : ℚ), (-63530052809927/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (29826479404029/16000000000000 : ℚ), (11/4 : ℚ), (133062368730071/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-18073983172739831/33310000000000000 : ℚ), (-2837621075510629/5572500000000000 : ℚ), (-21785113034486047/20270000000000000 : ℚ)]
          pairSlope := ![(1049768051456443/780703125000000 : ℚ), (7143386888074099/5572500000000000 : ℚ), (161077895243359/79179687500000 : ℚ)]
          pairLower := ![(147/272 : ℚ), (71/131 : ℚ), (4551/6016 : ℚ)]
          pairUpper := ![(17085/21824 : ℚ), (62/83 : ℚ), (11129/12032 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4537860914993/10000000000000 : ℚ),(2268930457497/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(6778745319097/10000000000000 : ℚ),(3389372659549/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(604828948773/1000000000000 : ℚ),(6048289487731/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(920509317413/5000000000000 : ℚ),(1841018634827/10000000000000 : ℚ)⟩, ⟨(1855514685479/10000000000000 : ℚ),(46387867137/250000000000 : ℚ)⟩, ⟨(232095797103/500000000000 : ℚ),(4641915942061/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(637575684671/1250000000000 : ℚ),(5100605477369/10000000000000 : ℚ)⟩, ⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(8069105202557/10000000000000 : ℚ),(4034552601279/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-282426434473429/200000000000000 : ℚ), (-17/10 : ℚ), (-42001335172673/40000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (96093109282797/40000000000000 : ℚ), (27/10 : ℚ), (398700145317033/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-476829703438241247/569455000000000000 : ℚ), (-11269979178025711/22290000000000000 : ℚ), (-16350518158523/11445312500000 : ℚ)]
          pairSlope := ![(7806525785512311/4448867187500000 : ℚ), (14331167378605877/11145000000000000 : ℚ), (27795830658523/11445312500000 : ℚ)]
          pairLower := ![(1097/1632 : ℚ), (71/131 : ℚ), (10567/12032 : ℚ)]
          pairUpper := ![(299/341 : ℚ), (62/83 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1544166734289/2500000000000 : ℚ),(6176666937157/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(8897510118777/10000000000000 : ℚ),(4448755059389/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7383336024389/10000000000000 : ℚ),(738333602439/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3421475838861/10000000000000 : ℚ),(1710737919431/5000000000000 : ℚ)⟩, ⟨(956610288803/5000000000000 : ℚ),(1913220577607/10000000000000 : ℚ)⟩, ⟨(3521498369227/5000000000000 : ℚ),(1408599347691/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7012540543829/10000000000000 : ℚ),(701254054383/1000000000000 : ℚ)⟩, ⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-115894375249489/80000000000000 : ℚ), (-7/4 : ℚ), (-85705224481727/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (195073855769573/80000000000000 : ℚ), (11/4 : ℚ), (160990553091797/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-484654505543360469/569455000000000000 : ℚ), (-2837621075510629/5572500000000000 : ℚ), (-83894516124039/57226562500000 : ℚ)]
          pairSlope := ![(62823501025092027/35590937500000000 : ℚ), (7143386888074099/5572500000000000 : ℚ), (141121078624039/57226562500000 : ℚ)]
          pairLower := ![(1097/1632 : ℚ), (71/131 : ℚ), (10567/12032 : ℚ)]
          pairUpper := ![(299/341 : ℚ), (62/83 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6121801748693/10000000000000 : ℚ),(3060900874347/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(8866993444071/10000000000000 : ℚ),(1108374180509/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7317752413263/10000000000000 : ℚ),(457359525829/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167709554587/500000000000 : ℚ),(3354191091741/10000000000000 : ℚ)⟩, ⟨(1855514685479/10000000000000 : ℚ),(46387867137/250000000000 : ℚ)⟩, ⟨(3498711929531/5000000000000 : ℚ),(6997423859063/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6966605617937/10000000000000 : ℚ),(3483302808969/5000000000000 : ℚ)⟩, ⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-37324709065077/40000000000000 : ℚ), (-17/10 : ℚ), (-147428554805879/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (370141160771529/200000000000000 : ℚ), (27/10 : ℚ), (63816481728801/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1381900307481468149/2434570000000000000 : ℚ), (-10000038279849/36250000000000 : ℚ), (-1480337624197349/1503000000000000 : ℚ)]
          pairSlope := ![(52871366618339951/38040156250000000 : ℚ), (33508423676141/36250000000000 : ℚ), (3552299137934/1834716796875 : ℚ)]
          pairLower := ![(3031/5456 : ℚ), (3/8 : ℚ), (547/752 : ℚ)]
          pairUpper := ![(2385/3008 : ℚ), (89/131 : ℚ), (22013/24064 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4336133964877/10000000000000 : ℚ),(2168066982439/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(6854465940213/10000000000000 : ℚ),(3427232970107/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5908933493407/10000000000000 : ℚ),(184654171669/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(1022565782447/5000000000000 : ℚ),(409026312979/2000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(846852174781/2000000000000 : ℚ),(2117130436953/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5344025095707/10000000000000 : ℚ),(1336006273927/2500000000000 : ℚ)⟩, ⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩, ⟨(7862140844561/10000000000000 : ℚ),(3931070422281/5000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-75996090100837/80000000000000 : ℚ), (-7/4 : ℚ), (-59773736729263/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (29826479404029/16000000000000 : ℚ), (11/4 : ℚ), (128000439901763/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1394943056127231133/2434570000000000000 : ℚ), (-54851784145027/199375000000000 : ℚ), (-45270130001689087/45090000000000000 : ℚ)]
          pairSlope := ![(52832603391497039/38040156250000000 : ℚ), (91049829891531/99687500000000 : ℚ), (43002540094213/22016601562500 : ℚ)]
          pairLower := ![(3031/5456 : ℚ), (3/8 : ℚ), (547/752 : ℚ)]
          pairUpper := ![(2385/3008 : ℚ), (89/131 : ℚ), (22013/24064 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4269552623517/10000000000000 : ℚ),(2134776311759/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(6778745319097/10000000000000 : ℚ),(3389372659549/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1454550453429/2500000000000 : ℚ),(5818201813717/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(992948753179/5000000000000 : ℚ),(1985897506359/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1041852155213/2500000000000 : ℚ),(4167408620853/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1056474483383/2000000000000 : ℚ),(1320593104229/2500000000000 : ℚ)⟩, ⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩, ⟨(244599977099/312500000000 : ℚ),(7827199267169/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-282426434473429/200000000000000 : ℚ), (-17/10 : ℚ), (-206311930208941/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (96093109282797/40000000000000 : ℚ), (27/10 : ℚ), (394269090688611/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-897909617170065073/1018070000000000000 : ℚ), (-10000038279849/36250000000000 : ℚ), (-22377647919857/16015625000000 : ℚ)]
          pairSlope := ![(57600351770835137/31814687500000000 : ℚ), (33508423676141/36250000000000 : ℚ), (38393272919857/16015625000000 : ℚ)]
          pairLower := ![(7527/10912 : ℚ), (3/8 : ℚ), (1299/1504 : ℚ)]
          pairUpper := ![(167/188 : ℚ), (89/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151699948683/250000000000 : ℚ),(6067997947321/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(8897510118777/10000000000000 : ℚ),(4448755059389/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1825319864299/2500000000000 : ℚ),(7301279457197/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3668912957637/10000000000000 : ℚ),(1834456478819/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(269299496443/400000000000 : ℚ),(1683121852769/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(907858767571/1250000000000 : ℚ),(7262870140569/10000000000000 : ℚ)⟩, ⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-115894375249489/80000000000000 : ℚ), (-7/4 : ℚ), (-84169700836267/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (195073855769573/80000000000000 : ℚ), (11/4 : ℚ), (31829804457803/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-91348768932849941/101807000000000000 : ℚ), (-54851784145027/199375000000000 : ℚ), (-22955119096517/16015625000000 : ℚ)]
          pairSlope := ![(1449869577729749/795367187500000 : ℚ), (91049829891531/99687500000000 : ℚ), (38970744096517/16015625000000 : ℚ)]
          pairLower := ![(7527/10912 : ℚ), (3/8 : ℚ), (1299/1504 : ℚ)]
          pairUpper := ![(167/188 : ℚ), (89/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6012121488303/10000000000000 : ℚ),(375757593019/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(8866993444071/10000000000000 : ℚ),(1108374180509/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3617023233841/5000000000000 : ℚ),(7234046467683/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3601415973529/10000000000000 : ℚ),(360141597353/1000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1336668185591/2000000000000 : ℚ),(1670835231989/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(7219983585009/10000000000000 : ℚ),(721998358501/1000000000000 : ℚ)⟩, ⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (7/8 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 1 (7/8 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-14708689346283/200000000000000 : ℚ), (-234236268512713/200000000000000 : ℚ), (-17/10 : ℚ), (-211257891640793/200000000000000 : ℚ)]
        slope := ![(74754750559617/200000000000000 : ℚ), (427074937472871/200000000000000 : ℚ), (27/10 : ℚ), (400194151961319/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-17231213501111877/20365000000000000 : ℚ), (-2617312702131817/3190000000000000 : ℚ), (-19141978521129097/15350000000000000 : ℚ)]
        pairSlope := ![(631588278588509/357978515625000 : ℚ), (5505904459783203/3190000000000000 : ℚ), (133779091631169/59960937500000 : ℚ)]
        pairLower := ![(369/544 : ℚ), (89/131 : ℚ), (9981/12032 : ℚ)]
        pairUpper := ![(4779/5456 : ℚ), (71/83 : ℚ), (2879/3008 : ℚ)]
        anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3106733700599/5000000000000 : ℚ),(6213467401199/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(3954397569193/5000000000000 : ℚ),(7908795138387/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3705501407049/5000000000000 : ℚ),(7411002814099/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3506341076389/10000000000000 : ℚ),(350634107639/1000000000000 : ℚ)⟩, ⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩, ⟨(6037509502773/10000000000000 : ℚ),(3018754751387/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(6992769386693/10000000000000 : ℚ),(3496384693347/5000000000000 : ℚ)⟩, ⟨(52477927973/80000000000 : ℚ),(3279870498313/5000000000000 : ℚ)⟩, ⟨(17767746309/20000000000 : ℚ),(8883873154501/10000000000000 : ℚ)⟩] }
      { offset := ![(-5714333660711/80000000000000 : ℚ), (-95786985192371/80000000000000 : ℚ), (-7/4 : ℚ), (-86225339326291/80000000000000 : ℚ)]
        slope := ![(5746986995893/16000000000000 : ℚ), (172797021333563/80000000000000 : ℚ), (11/4 : ℚ), (6464463722761/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-17516834449793749/20365000000000000 : ℚ), (-1595396856933943/1914000000000000 : ℚ), (-9797263141531277/7675000000000000 : ℚ)]
        pairSlope := ![(10166933268209201/5727656250000000 : ℚ), (16606816507652177/9570000000000000 : ℚ), (135504223154203/59960937500000 : ℚ)]
        pairLower := ![(369/544 : ℚ), (89/131 : ℚ), (9981/12032 : ℚ)]
        pairUpper := ![(4779/5456 : ℚ), (71/83 : ℚ), (2879/3008 : ℚ)]
        anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6158952809019/10000000000000 : ℚ),(307947640451/500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(981801257577/1250000000000 : ℚ),(7854410060617/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7345981503137/10000000000000 : ℚ),(3672990751569/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(137557895871/400000000000 : ℚ),(429868424597/1250000000000 : ℚ)⟩, ⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩, ⟨(747669478131/1250000000000 : ℚ),(5981355825049/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(6946600758241/10000000000000 : ℚ),(3473300379121/5000000000000 : ℚ)⟩, ⟨(6508721738561/10000000000000 : ℚ),(3254360869281/5000000000000 : ℚ)⟩, ⟨(8864424402797/10000000000000 : ℚ),(4432212201399/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-14708689346283/200000000000000 : ℚ), (-301980874526289/200000000000000 : ℚ), (-17/10 : ℚ), (-50286153041193/40000000000000 : ℚ)]
        slope := ![(74754750559617/200000000000000 : ℚ), (100230098666283/40000000000000 : ℚ), (27/10 : ℚ), (446554207586259/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-1923888957227991331/1770730000000000000 : ℚ), (-2617312702131817/3190000000000000 : ℚ), (-30210393277793/20029296875000 : ℚ)]
        pairSlope := ![(56776066328773011/27667656250000000 : ℚ), (5505904459783203/3190000000000000 : ℚ), (50239690152793/20029296875000 : ℚ)]
        pairLower := ![(2515/3264 : ℚ), (89/131 : ℚ), (22013/24064 : ℚ)]
        pairUpper := ![(317/341 : ℚ), (71/83 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4440895213621/5000000000000 : ℚ),(8881790427243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(924377813257/1250000000000 : ℚ),(7395022506057/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(4640282345661/5000000000000 : ℚ),(9280564691323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2067380590677/2500000000000 : ℚ),(8269522362709/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(4946832053007/10000000000000 : ℚ),(309177003313/625000000000 : ℚ)⟩, ⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩, ⟨(7862140844561/10000000000000 : ℚ),(3931070422281/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2052878249707/2500000000000 : ℚ),(8211512998829/10000000000000 : ℚ)⟩, ⟨(52477927973/80000000000 : ℚ),(3279870498313/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-5714333660711/80000000000000 : ℚ), (-24814461714271/16000000000000 : ℚ), (-7/4 : ℚ), (-102953351601713/80000000000000 : ℚ)]
        slope := ![(5746986995893/16000000000000 : ℚ), (40744912062613/16000000000000 : ℚ), (11/4 : ℚ), (180915618185379/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1964518982551359667/1770730000000000000 : ℚ), (-1595396856933943/1914000000000000 : ℚ), (-62063040693057/40058593750000 : ℚ)]
        pairSlope := ![(7171244580032313/3458457031250000 : ℚ), (16606816507652177/9570000000000000 : ℚ), (102121634443057/40058593750000 : ℚ)]
        pairLower := ![(2515/3264 : ℚ), (89/131 : ℚ), (22013/24064 : ℚ)]
        pairUpper := ![(317/341 : ℚ), (71/83 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1772461551019/2000000000000 : ℚ),(1107788469387/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1838452707173/2500000000000 : ℚ),(7353810828693/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(9260207286957/10000000000000 : ℚ),(4630103643479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2055859297561/2500000000000 : ℚ),(1644687438049/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(244138663317/500000000000 : ℚ),(4882773266341/10000000000000 : ℚ)⟩, ⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩, ⟨(244599977099/312500000000 : ℚ),(7827199267169/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2045400875671/2500000000000 : ℚ),(1636320700537/2000000000000 : ℚ)⟩, ⟨(6508721738561/10000000000000 : ℚ),(3254360869281/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.split 2 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-221691939165477/200000000000000 : ℚ), (-17/10 : ℚ), (-188836096263139/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (412527845877363/200000000000000 : ℚ), (27/10 : ℚ), (74579623538589/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1234665636109500611/1522105000000000000 : ℚ), (-2068598274465541/3890000000000000 : ℚ), (-8681401655296607/7451250000000000 : ℚ)]
          pairSlope := ![(1015646393822159/594572265625000 : ℚ), (321263557484111/243125000000000 : ℚ), (15554184009241/7276611328125 : ℚ)]
          pairLower := ![(7517/10912 : ℚ), (9/16 : ℚ), (1217/1504 : ℚ)]
          pairUpper := ![(5037/6016 : ℚ), (98/131 : ℚ), (44905/48128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1630087787981/2500000000000 : ℚ),(260814046077/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5554002831267/10000000000000 : ℚ),(1388500707817/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1909851138321/2500000000000 : ℚ),(1527880910657/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6905520698017/10000000000000 : ℚ),(3452760349009/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3655767106897/10000000000000 : ℚ),(1827883553449/5000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(5645668883399/10000000000000 : ℚ),(28228344417/50000000000 : ℚ)⟩]
          upperPowers := ![⟨(6190605551577/10000000000000 : ℚ),(3095302775789/5000000000000 : ℚ)⟩, ⟨(2283746582351/5000000000000 : ℚ),(4567493164703/10000000000000 : ℚ)⟩, ⟨(8293189565823/10000000000000 : ℚ),(64790543483/78125000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-90564833842249/80000000000000 : ℚ), (-7/4 : ℚ), (-76913861478227/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (166741138999501/80000000000000 : ℚ), (11/4 : ℚ), (150275989200161/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1253955629226783429/1522105000000000000 : ℚ), (-208506684528881/389000000000000 : ℚ), (-17750913940449949/14902500000000000 : ℚ)]
          pairSlope := ![(8166074585513031/4756578125000000 : ℚ), (80125224691063/60781250000000 : ℚ), (125879327649047/58212890625000 : ℚ)]
          pairLower := ![(7517/10912 : ℚ), (9/16 : ℚ), (1217/1504 : ℚ)]
          pairUpper := ![(5037/6016 : ℚ), (98/131 : ℚ), (44905/48128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(808614587877/1250000000000 : ℚ),(6468916703017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5493847248443/10000000000000 : ℚ),(1373461812111/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1515828536359/2000000000000 : ℚ),(1894785670449/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(273229071273/400000000000 : ℚ),(3415363390913/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3588273440441/10000000000000 : ℚ),(1794136720221/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(5586213633867/10000000000000 : ℚ),(1396553408467/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3067936337353/5000000000000 : ℚ),(6135872674707/10000000000000 : ℚ)⟩, ⟨(4501690624413/10000000000000 : ℚ),(2250845312207/5000000000000 : ℚ)⟩, ⟨(2066124300217/2500000000000 : ℚ),(8264497200869/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-247218401162123/200000000000000 : ℚ), (-17/10 : ℚ), (-220110954481491/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (441828982244961/200000000000000 : ℚ), (27/10 : ℚ), (82134614180043/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-115726725978943767/117590000000000000 : ℚ), (-2474371237895973/3365000000000000 : ℚ), (-3890065191327053/3045000000000000 : ℚ)]
          pairSlope := ![(176707060004697/91867187500000 : ℚ), (6768566482199/4206250000000 : ℚ), (107600468233051/47578125000000 : ℚ)]
          pairLower := ![(1499/1984 : ℚ), (21/32 : ℚ), (2557/3008 : ℚ)]
          pairUpper := ![(663/752 : ℚ), (107/131 : ℚ), (5723/6016 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1294770320479/2000000000000 : ℚ),(1618462900599/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(8182018189721/10000000000000 : ℚ),(4091009094861/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3802528434261/5000000000000 : ℚ),(7605056868523/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2345696986513/5000000000000 : ℚ),(4691393973027/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(6449452068583/10000000000000 : ℚ),(806181508573/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(3558511399723/5000000000000 : ℚ),(7117022799447/10000000000000 : ℚ)⟩, ⟨(5790335145397/10000000000000 : ℚ),(2895167572699/5000000000000 : ℚ)⟩, ⟨(2184705933279/2500000000000 : ℚ),(8738823733117/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-101196847569171/80000000000000 : ℚ), (-7/4 : ℚ), (-89907058575527/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (35789051523357/16000000000000 : ℚ), (11/4 : ℚ), (165969452162833/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-58973373711722929/58795000000000000 : ℚ), (-5017214523170217/6730000000000000 : ℚ), (-3983636625767063/3045000000000000 : ℚ)]
          pairSlope := ![(3564173675598991/1837343750000000 : ℚ), (271637634761/168250000000 : ℚ), (109028398984219/47578125000000 : ℚ)]
          pairLower := ![(1499/1984 : ℚ), (21/32 : ℚ), (2557/3008 : ℚ)]
          pairUpper := ![(663/752 : ℚ), (107/131 : ℚ), (5723/6016 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6421932755393/10000000000000 : ℚ),(3210966377697/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8133875346217/10000000000000 : ℚ),(4066937673109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7544066007401/10000000000000 : ℚ),(3772033003701/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2313049400179/5000000000000 : ℚ),(4626098800359/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(6397281542227/10000000000000 : ℚ),(1599320385557/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(7072340170021/10000000000000 : ℚ),(3536170085011/5000000000000 : ℚ)⟩, ⟨(573204149407/1000000000000 : ℚ),(5732041494071/10000000000000 : ℚ)⟩, ⟨(1089629339013/1250000000000 : ℚ),(1743406942421/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (15/16 : ℚ)
      (.cell
        { offset := ![(-14708689346283/200000000000000 : ℚ), (-301980874526289/200000000000000 : ℚ), (-17/10 : ℚ), (-249416389360399/200000000000000 : ℚ)]
          slope := ![(74754750559617/200000000000000 : ℚ), (100230098666283/40000000000000 : ℚ), (27/10 : ℚ), (444298267010061/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-8736727699688585843/7834370000000000000 : ℚ), (-19359940484601179/27780000000000000 : ℚ), (-1588852647334/1061279296875 : ℚ)]
          pairSlope := ![(255115188965677711/122412031250000000 : ℚ), (43395882139492559/27780000000000000 : ℚ), (2650131944209/1061279296875 : ℚ)]
          pairLower := ![(17085/21824 : ℚ), (143/227 : ℚ), (43781/48128 : ℚ)]
          pairUpper := ![(223/239 : ℚ), (107/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4440895213621/5000000000000 : ℚ),(8881790427243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7335776157657/10000000000000 : ℚ),(3667888078829/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(4640282345661/5000000000000 : ℚ),(9280564691323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8227745685371/10000000000000 : ℚ),(2056936421343/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1032684591623/2000000000000 : ℚ),(1290855739529/2500000000000 : ℚ)⟩, ⟨(2871689542983/10000000000000 : ℚ),(358961192873/1250000000000 : ℚ)⟩, ⟨(7744568558119/10000000000000 : ℚ),(193614213953/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(32397301109/39062500000 : ℚ),(1658741816781/2000000000000 : ℚ)⟩, ⟨(5790335145397/10000000000000 : ℚ),(2895167572699/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-5714333660711/80000000000000 : ℚ), (-24814461714271/16000000000000 : ℚ), (-7/4 : ℚ), (-102113313075407/80000000000000 : ℚ)]
          slope := ![(5746986995893/16000000000000 : ℚ), (40744912062613/16000000000000 : ℚ), (11/4 : ℚ), (7198993677953/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1115664580735182649/979296250000000000 : ℚ), (-13073664546143881/18520000000000000 : ℚ), (-604378688429/393066406250 : ℚ)]
          pairSlope := ![(257896986681062597/122412031250000000 : ℚ), (29002916883218709/18520000000000000 : ℚ), (997445094679/393066406250 : ℚ)]
          pairLower := ![(17085/21824 : ℚ), (143/227 : ℚ), (43781/48128 : ℚ)]
          pairUpper := ![(223/239 : ℚ), (107/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1772461551019/2000000000000 : ℚ),(1107788469387/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7293808076813/10000000000000 : ℚ),(3646904038407/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(9260207286957/10000000000000 : ℚ),(4630103643479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8180674634037/10000000000000 : ℚ),(4090337317019/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(637575684671/1250000000000 : ℚ),(5100605477369/10000000000000 : ℚ)⟩, ⟨(2806099043599/10000000000000 : ℚ),(7015247609/25000000000 : ℚ)⟩, ⟨(7707998505843/10000000000000 : ℚ),(1926999626461/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(8265024509271/10000000000000 : ℚ),(1033128063659/1250000000000 : ℚ)⟩, ⟨(573204149407/1000000000000 : ℚ),(5732041494071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-14708689346283/200000000000000 : ℚ), (-301980874526289/200000000000000 : ℚ), (-17/10 : ℚ), (-248079135407047/200000000000000 : ℚ)]
          slope := ![(74754750559617/200000000000000 : ℚ), (100230098666283/40000000000000 : ℚ), (27/10 : ℚ), (442796921241813/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2406118146628277/2128780000000000 : ℚ), (-2349808249338083/4105000000000000 : ℚ), (-3331755257861/2242187500000 : ℚ)]
          pairSlope := ![(17473244361302573/8315546875000000 : ℚ), (89390462042949/64140625000000 : ℚ), (5573942757861/2242187500000 : ℚ)]
          pairLower := ![(12055/15296 : ℚ), (9/16 : ℚ), (2721/3008 : ℚ)]
          pairUpper := ![(44/47 : ℚ), (179/227 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(4440895213621/5000000000000 : ℚ),(8881790427243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7296445159029/10000000000000 : ℚ),(729644515903/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(276869446517/2000000000000 : ℚ),(692173616293/5000000000000 : ℚ)⟩, ⟨(4640282345661/5000000000000 : ℚ),(9280564691323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8199942985959/10000000000000 : ℚ),(204998574649/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5257644497929/10000000000000 : ℚ),(525764449793/1000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(7628109464739/10000000000000 : ℚ),(381405473237/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(8368700201891/10000000000000 : ℚ),(2092175050473/2500000000000 : ℚ)⟩, ⟨(5265424249617/10000000000000 : ℚ),(2632712124809/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-5714333660711/80000000000000 : ℚ), (-24814461714271/16000000000000 : ℚ), (-7/4 : ℚ), (-101555718421903/80000000000000 : ℚ)]
          slope := ![(5746986995893/16000000000000 : ℚ), (40744912062613/16000000000000 : ℚ), (11/4 : ℚ), (179348825957257/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1229325980037309729/1064390000000000000 : ℚ), (-2372190070066933/4105000000000000 : ℚ), (-34214079375279/22421875000000 : ℚ)]
          pairSlope := ![(17667971589714937/8315546875000000 : ℚ), (178656464974223/128281250000000 : ℚ), (56635954375279/22421875000000 : ℚ)]
          pairLower := ![(12055/15296 : ℚ), (9/16 : ℚ), (2721/3008 : ℚ)]
          pairUpper := ![(44/47 : ℚ), (179/227 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1772461551019/2000000000000 : ℚ),(1107788469387/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7253979887277/10000000000000 : ℚ),(3626989943639/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1306133408157/10000000000000 : ℚ),(653066704079/5000000000000 : ℚ)⟩, ⟨(9260207286957/10000000000000 : ℚ),(4630103643479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8152219361693/10000000000000 : ℚ),(4076109680847/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2597710134779/5000000000000 : ℚ),(5195420269559/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(1517991877657/2000000000000 : ℚ),(3794979694143/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1042643317317/1250000000000 : ℚ),(8341146538537/10000000000000 : ℚ)⟩, ⟨(5203250419517/10000000000000 : ℚ),(2601625209759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,3/4] : Fin 4 → ℝ) i) ((![0,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,1/2,-1,3/4] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![0,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1/2,-1,3/4] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![0,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace0Part010
end

section
namespace HlawkaHalfMinSixRelativeFace2Part005
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 2 (-5/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (7/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (7/8 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-11486897162591/200000000000000 : ℚ), (-17/10 : ℚ), (-30227918811447/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (63978592415409/200000000000000 : ℚ), (27/10 : ℚ), (-117654494755059/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-412708711346063/1183250000000000 : ℚ), (-245161864385114661/529490000000000000 : ℚ), (-126585097416232899/589750000000000000 : ℚ)]
          pairSlope := ![(-101871886698739/92441406250000 : ℚ), (-40190749565069631/33093125000000000 : ℚ), (3979069809035961/4607421875000000 : ℚ)]
          pairLower := ![(-293/376 : ℚ), (-245/341 : ℚ), (24/83 : ℚ)]
          pairUpper := ![(-4643/12032 : ℚ), (-431/816 : ℚ), (5977/8384 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(889056435629/10000000000000 : ℚ),(88905643563/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1184788748433/10000000000000 : ℚ),(592394374217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(544696734977/2500000000000 : ℚ),(2178786939909/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5099591559687/10000000000000 : ℚ),(637448944961/1250000000000 : ℚ)⟩, ⟨(409554407939/1000000000000 : ℚ),(4095544079391/10000000000000 : ℚ)⟩, ⟨(175399967089/5000000000000 : ℚ),(350799934179/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(764617657613/10000000000000 : ℚ),(382308828807/5000000000000 : ℚ)⟩, ⟨(1784535536749/10000000000000 : ℚ),(7138142147/40000000000 : ℚ)⟩, ⟨(1002596932187/2500000000000 : ℚ),(4010387728749/10000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-4442280689879/80000000000000 : ℚ), (-7/4 : ℚ), (-11901264137263/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (979214279659/3200000000000 : ℚ), (11/4 : ℚ), (-45832460467717/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-16548229344228701/47330000000000000 : ℚ), (-246499555628937499/529490000000000000 : ℚ), (-7873187104066621/36859375000000000 : ℚ)]
          pairSlope := ![(-40488840595299/36976562500000 : ℚ), (-19998915457706889/16546562500000000 : ℚ), (1964426903010027/2303710937500000 : ℚ)]
          pairLower := ![(-293/376 : ℚ), (-245/341 : ℚ), (24/83 : ℚ)]
          pairUpper := ![(-4643/12032 : ℚ), (-431/816 : ℚ), (5977/8384 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(850090295517/10000000000000 : ℚ),(425045147759/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(278185874903/2500000000000 : ℚ),(1112743499613/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2083293657623/10000000000000 : ℚ),(260411707203/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2518195170911/5000000000000 : ℚ),(5036390341823/10000000000000 : ℚ)⟩, ⟨(251774769543/625000000000 : ℚ),(4028396312689/10000000000000 : ℚ)⟩, ⟨(329697884623/10000000000000 : ℚ),(20606117789/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(729066874237/10000000000000 : ℚ),(364533437119/5000000000000 : ℚ)⟩, ⟨(172848078653/1000000000000 : ℚ),(1728480786531/10000000000000 : ℚ)⟩, ⟨(3943101550603/10000000000000 : ℚ),(985775387651/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-9867877571547/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-58142320400187/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1539460509672227/11127500000000000 : ℚ), (-6659845464204047/32568125000000000 : ℚ), (-79126213972383021/269168000000000000 : ℚ)]
          pairSlope := ![(-28706435511597/43466796875000 : ℚ), (-24005600555316699/32568125000000000 : ℚ), (42007766476314971/42057500000000000 : ℚ)]
          pairLower := ![(-7369/12032 : ℚ), (-3041/5456 : ℚ), (945/2656 : ℚ)]
          pairUpper := ![(-1459/6016 : ℚ), (-151/408 : ℚ), (3113/4192 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(290231693279/10000000000000 : ℚ),(1813948083/62500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13458870463/125000000000 : ℚ),(1076709637041/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2661282510367/10000000000000 : ℚ),(83165078449/312500000000 : ℚ)⟩, ⟨(1031700312941/5000000000000 : ℚ),(2063400625883/10000000000000 : ℚ)⟩, ⟨(307057773457/5000000000000 : ℚ),(122823109383/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(218181615763/10000000000000 : ℚ),(54545403941/2500000000000 : ℚ)⟩, ⟨(683054437893/10000000000000 : ℚ),(341527218947/5000000000000 : ℚ)⟩, ⟨(4477609198741/10000000000000 : ℚ),(2238804599371/5000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-3805442665637/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-22184701665071/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1215946391325339/8902000000000000 : ℚ), (-52786609974245977/260545000000000000 : ℚ), (-98858686886512723/336460000000000000 : ℚ)]
          pairSlope := ![(-112497990817323/173867187500000 : ℚ), (-2354794610599233/3256812500000000 : ℚ), (10406242002490563/10514375000000000 : ℚ)]
          pairLower := ![(-7369/12032 : ℚ), (-3041/5456 : ℚ), (945/2656 : ℚ)]
          pairUpper := ![(-1459/6016 : ℚ), (-151/408 : ℚ), (3113/4192 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135908666629/5000000000000 : ℚ),(271817333259/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100839553023/1000000000000 : ℚ),(1008395530231/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(103873438409/400000000000 : ℚ),(1298417980113/5000000000000 : ℚ)⟩, ⟨(2003967439663/10000000000000 : ℚ),(125247964979/625000000000 : ℚ)⟩, ⟨(18224696333/312500000000 : ℚ),(583190282657/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(50815421879/2500000000000 : ℚ),(203261687517/10000000000000 : ℚ)⟩, ⟨(649936843033/10000000000000 : ℚ),(324968421517/5000000000000 : ℚ)⟩, ⟨(220573880039/500000000000 : ℚ),(4411477600781/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-163051373441549/200000000000000 : ℚ), (-17/10 : ℚ), (-12599845992671/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (339973180460829/200000000000000 : ℚ), (27/10 : ℚ), (-67814440560657/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-63442547683877/399687500000000 : ℚ), (-245161864385114661/529490000000000000 : ℚ), (-281415645949527/295000000000000 : ℚ)]
          pairSlope := ![(-74149888617751/99921875000000 : ℚ), (-40190749565069631/33093125000000000 : ℚ), (576415645949527/295000000000000 : ℚ)]
          pairLower := ![(-503/752 : ℚ), (-245/341 : ℚ), (107/166 : ℚ)]
          pairUpper := ![(-733/3008 : ℚ), (-431/816 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74116741133/2000000000000 : ℚ),(185291852833/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(6295799638163/10000000000000 : ℚ),(1573949909541/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251164594669/2000000000000 : ℚ),(627911486673/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3376333905831/10000000000000 : ℚ),(422041738229/1250000000000 : ℚ)⟩, ⟨(409554407939/1000000000000 : ℚ),(4095544079391/10000000000000 : ℚ)⟩, ⟨(305523318133/1000000000000 : ℚ),(3055233181331/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(44203899313/2000000000000 : ℚ),(110509748283/5000000000000 : ℚ)⟩, ⟨(1784535536749/10000000000000 : ℚ),(7138142147/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-976207738203/16000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (-5198511329979/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1005603026915367/6395000000000000 : ℚ), (-246499555628937499/529490000000000000 : ℚ), (-286923149904249/295000000000000 : ℚ)]
          pairSlope := ![(-18231112669139/24980468750000 : ℚ), (-19998915457706889/16546562500000000 : ℚ), (581923149904249/295000000000000 : ℚ)]
          pairLower := ![(-503/752 : ℚ), (-245/341 : ℚ), (107/166 : ℚ)]
          pairUpper := ![(-733/3008 : ℚ), (-431/816 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69729124157/2000000000000 : ℚ),(174322810393/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(590739923861/5000000000000 : ℚ),(1181479847723/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3309122901741/10000000000000 : ℚ),(1654561450871/5000000000000 : ℚ)⟩, ⟨(251774769543/625000000000 : ℚ),(4028396312689/10000000000000 : ℚ)⟩, ⟨(747219427999/2500000000000 : ℚ),(2988877711997/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(41190957569/2000000000000 : ℚ),(102977393923/5000000000000 : ℚ)⟩, ⟨(172848078653/1000000000000 : ℚ),(1728480786531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-2740068517639/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-25949392161903/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4192596045658933/95630000000000000 : ℚ), (-6659845464204047/32568125000000000 : ℚ), (-136052167925197/133671875000000 : ℚ)]
          pairSlope := ![(-37958676313663/93388671875000 : ℚ), (-24005600555316699/32568125000000000 : ℚ), (269724042925197/133671875000000 : ℚ)]
          pairLower := ![(-12331/24064 : ℚ), (-3041/5456 : ℚ), (3601/5312 : ℚ)]
          pairUpper := ![(-173/1504 : ℚ), (-151/408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80590250517/10000000000000 : ℚ),(40295125259/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(240272149647/5000000000000 : ℚ),(96108859859/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(822190202377/5000000000000 : ℚ),(328876080951/2000000000000 : ℚ)⟩, ⟨(1031700312941/5000000000000 : ℚ),(2063400625883/10000000000000 : ℚ)⟩, ⟨(3500625471681/10000000000000 : ℚ),(1750312735841/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1819848931/625000000000 : ℚ),(29117582897/10000000000000 : ℚ)⟩, ⟨(683054437893/10000000000000 : ℚ),(341527218947/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-206380181929/16000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-9669044616011/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1019937043998817/23907500000000000 : ℚ), (-52786609974245977/260545000000000000 : ℚ), (-17356093889021/16708984375000 : ℚ)]
          pairSlope := ![(-147033301969/373554687500 : ℚ), (-2354794610599233/3256812500000000 : ℚ), (34065078264021/16708984375000 : ℚ)]
          pairLower := ![(-12331/24064 : ℚ), (-3041/5456 : ℚ), (3601/5312 : ℚ)]
          pairUpper := ![(-173/1504 : ℚ), (-151/408 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7370720783/1000000000000 : ℚ),(73707207831/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109875507/2500000000 : ℚ),(439502028001/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1590317422463/10000000000000 : ℚ),(12424354863/78125000000 : ℚ)⟩, ⟨(2003967439663/10000000000000 : ℚ),(125247964979/625000000000 : ℚ)⟩, ⟨(3433237925007/10000000000000 : ℚ),(214577370313/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(26133358963/10000000000000 : ℚ),(6533339741/2500000000000 : ℚ)⟩, ⟨(649936843033/10000000000000 : ℚ),(324968421517/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-13/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-13/16 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-260644502897461/200000000000000 : ℚ), (-11486897162591/200000000000000 : ℚ), (-17/10 : ℚ), (-54151192494997/200000000000000 : ℚ)]
        slope := ![(-456788743414569/200000000000000 : ℚ), (63978592415409/200000000000000 : ℚ), (27/10 : ℚ), (-6793453340001/8000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-5076181509593711/8661000000000000 : ℚ), (-10031440466436611/19213200000000000 : ℚ), (-7360654762556231/22750000000000000 : ℚ)]
        pairSlope := ![(-49552806872621/33832031250000 : ℚ), (-19617722931283807/15010312500000000 : ℚ), (567571040683607/533203125000000 : ℚ)]
        pairLower := ![(-41/47 : ℚ), (-35/47 : ℚ), (48/131 : ℚ)]
        pairUpper := ![(-12331/24064 : ℚ), (-3041/5456 : ℚ), (99/128 : ℚ)]
        anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(398170533051/2500000000000 : ℚ),(318536426441/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1184788748433/10000000000000 : ℚ),(592394374217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3145117287037/10000000000000 : ℚ),(1572558643519/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(6915955603969/10000000000000 : ℚ),(691595560397/1000000000000 : ℚ)⟩, ⟨(1127871212541/2500000000000 : ℚ),(902296970033/2000000000000 : ℚ)⟩, ⟨(332421302617/5000000000000 : ℚ),(132968521047/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(822190202377/5000000000000 : ℚ),(328876080951/2000000000000 : ℚ)⟩, ⟨(1031700312941/5000000000000 : ℚ),(2063400625883/10000000000000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩] }
      { offset := ![(-106797254831733/80000000000000 : ℚ), (-4442280689879/80000000000000 : ℚ), (-7/4 : ℚ), (-21551711097473/80000000000000 : ℚ)]
        slope := ![(-185185387688499/80000000000000 : ℚ), (979214279659/3200000000000 : ℚ), (11/4 : ℚ), (-66878132844523/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1603635206358277/2706562500000000 : ℚ), (-252700549537918259/480330000000000000 : ℚ), (-7370743075533781/22750000000000000 : ℚ)]
        pairSlope := ![(-15505803932026/10572509765625 : ℚ), (-39130015485185471/30020625000000000 : ℚ), (281739749883041/266601562500000 : ℚ)]
        pairLower := ![(-41/47 : ℚ), (-35/47 : ℚ), (48/131 : ℚ)]
        pairUpper := ![(-12331/24064 : ℚ), (-3041/5456 : ℚ), (99/128 : ℚ)]
        anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(384851983883/2500000000000 : ℚ),(1539407935533/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(278185874903/2500000000000 : ℚ),(1112743499613/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(189994695581/625000000000 : ℚ),(3039915129297/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(6868888973791/10000000000000 : ℚ),(214652780431/312500000000 : ℚ)⟩, ⟨(1111368341559/2500000000000 : ℚ),(4445473366237/10000000000000 : ℚ)⟩, ⟨(79036436803/1250000000000 : ℚ),(25291659777/400000000000 : ℚ)⟩]
        upperPowers := ![⟨(1590317422463/10000000000000 : ℚ),(12424354863/78125000000 : ℚ)⟩, ⟨(2003967439663/10000000000000 : ℚ),(125247964979/625000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-260644502897461/200000000000000 : ℚ), (-163051373441549/200000000000000 : ℚ), (-17/10 : ℚ), (-35432027844877/200000000000000 : ℚ)]
        slope := ![(-456788743414569/200000000000000 : ℚ), (339973180460829/200000000000000 : ℚ), (27/10 : ℚ), (-26006101759053/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-952590536462669/2383000000000000 : ℚ), (-10031440466436611/19213200000000000 : ℚ), (-213330139580159/207500000000000 : ℚ)]
        pairSlope := ![(-55439774094119/46542968750000 : ℚ), (-19617722931283807/15010312500000000 : ℚ), (420830139580159/207500000000000 : ℚ)]
        pairLower := ![(-38/47 : ℚ), (-35/47 : ℚ), (179/262 : ℚ)]
        pairUpper := ![(-2481/6016 : ℚ), (-3041/5456 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130264808253/1250000000000 : ℚ),(41684738641/400000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(6295799638163/10000000000000 : ℚ),(1573949909541/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2407972385097/10000000000000 : ℚ),(1203986192549/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(5633152316833/10000000000000 : ℚ),(2816576158417/5000000000000 : ℚ)⟩, ⟨(1127871212541/2500000000000 : ℚ),(902296970033/2000000000000 : ℚ)⟩, ⟨(3575112372821/10000000000000 : ℚ),(1787556186411/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(36594946821/400000000000 : ℚ),(457436835263/5000000000000 : ℚ)⟩, ⟨(1031700312941/5000000000000 : ℚ),(2063400625883/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-13991310885717/80000000000000 : ℚ)]
        slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (-50802778155019/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-9570934525225283/23830000000000000 : ℚ), (-252700549537918259/480330000000000000 : ℚ), (-87099351632301/83000000000000 : ℚ)]
        pairSlope := ![(-110411458991239/93085937500000 : ℚ), (-39130015485185471/30020625000000000 : ℚ), (170099351632301/83000000000000 : ℚ)]
        pairLower := ![(-38/47 : ℚ), (-35/47 : ℚ), (179/262 : ℚ)]
        pairUpper := ![(-2481/6016 : ℚ), (-3041/5456 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(499689674489/5000000000000 : ℚ),(999379348979/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2255094911/9765625000 : ℚ),(461843437773/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(557359979269/1000000000000 : ℚ),(5573599792691/10000000000000 : ℚ)⟩, ⟨(1111368341559/2500000000000 : ℚ),(4445473366237/10000000000000 : ℚ)⟩, ⟨(876914583661/2500000000000 : ℚ),(701531666929/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(27351244863/312500000000 : ℚ),(875239835617/10000000000000 : ℚ)⟩, ⟨(2003967439663/10000000000000 : ℚ),(125247964979/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-4253433413213/40000000000000 : ℚ)]
        slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-94289852741697/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-3664655259046223/13670000000000000 : ℚ), (-4881436067754389/20610000000000000 : ℚ), (-62130262441853/152500000000000 : ℚ)]
        pairSlope := ![(-2471933189507/2669921875000 : ℚ), (-5962350117414889/7406718750000000 : ℚ), (578954024938063/486093750000000 : ℚ)]
        pairLower := ![(-131/188 : ℚ), (-437/752 : ℚ), (1785/4192 : ℚ)]
        pairUpper := ![(-4283/12032 : ℚ), (-1081/2728 : ℚ), (51/64 : ℚ)]
        anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(312752456853/5000000000000 : ℚ),(625504913707/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(349221676821/2000000000000 : ℚ),(873054192053/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(377056390047/1000000000000 : ℚ),(3770563900471/10000000000000 : ℚ)⟩, ⟨(1154733365021/5000000000000 : ℚ),(2309466730043/10000000000000 : ℚ)⟩, ⟨(997437645617/10000000000000 : ℚ),(498718822809/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(61490450961/1000000000000 : ℚ),(614904509611/10000000000000 : ℚ)⟩, ⟨(410695164807/5000000000000 : ℚ),(164278065923/2000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
      { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-8318915975409/80000000000000 : ℚ)]
        slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-7298470391927/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-548219277679889/2050500000000000 : ℚ), (-1616314642988393/6870000000000000 : ℚ), (-12485048502521/30500000000000 : ℚ)]
        pairSlope := ![(-36649625660437/40048828125000 : ℚ), (-15635844733487/19751250000000 : ℚ), (576403795793251/486093750000000 : ℚ)]
        pairLower := ![(-131/188 : ℚ), (-437/752 : ℚ), (1785/4192 : ℚ)]
        pairUpper := ![(-4283/12032 : ℚ), (-1081/2728 : ℚ), (51/64 : ℚ)]
        anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(148552070989/2500000000000 : ℚ),(594208283957/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(414685817723/2500000000000 : ℚ),(1658743270893/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(148122819059/400000000000 : ℚ),(925767619119/2500000000000 : ℚ)⟩, ⟨(112381518083/500000000000 : ℚ),(2247630361661/10000000000000 : ℚ)⟩, ⟨(955755053049/10000000000000 : ℚ),(19115101061/200000000000 : ℚ)⟩]
        upperPowers := ![⟨(583953398991/10000000000000 : ℚ),(36497087437/625000000000 : ℚ)⟩, ⟨(9802992377/125000000000 : ℚ),(784239390161/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
    )
    (.split 0 (15/16 : ℚ)
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-9027562216309/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-10994743863009/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21077044416328457/148910000000000000 : ℚ), (-521423187511532979/2263210000000000000 : ℚ), (-408545457533881/376093750000000 : ℚ)]
          pairSlope := ![(-92632174480813/145419921875000 : ℚ), (-111561741114899317/141450625000000000 : ℚ), (784639207533881/376093750000000 : ℚ)]
          pairLower := ![(-27707/48128 : ℚ), (-2179/3824 : ℚ), (5977/8384 : ℚ)]
          pairUpper := ![(-801/3008 : ℚ), (-1081/2728 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(66379133943/2500000000000 : ℚ),(265516535773/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1018031839167/10000000000000 : ℚ),(15906747487/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(450347295531/2000000000000 : ℚ),(281467059707/1250000000000 : ℚ)⟩, ⟨(2190262844797/10000000000000 : ℚ),(1095131422399/5000000000000 : ℚ)⟩, ⟨(1002596932187/2500000000000 : ℚ),(4010387728749/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(70209787069/2500000000000 : ℚ),(280839148277/10000000000000 : ℚ)⟩, ⟨(410695164807/5000000000000 : ℚ),(164278065923/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-3475650665589/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-20941151189893/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-20789329925125779/148910000000000000 : ℚ), (-517644613070364681/2263210000000000000 : ℚ), (-104339986717719/94023437500000 : ℚ)]
          pairSlope := ![(-18119047231293/29083984375000 : ℚ), (-109639615877441441/141450625000000000 : ℚ), (198363424217719/94023437500000 : ℚ)]
          pairLower := ![(-27707/48128 : ℚ), (-2179/3824 : ℚ), (5977/8384 : ℚ)]
          pairUpper := ![(-801/3008 : ℚ), (-1081/2728 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124130380913/5000000000000 : ℚ),(248260761827/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(951870508631/10000000000000 : ℚ),(118983813579/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(438083749489/2000000000000 : ℚ),(1095209373723/5000000000000 : ℚ)⟩, ⟨(2129527257219/10000000000000 : ℚ),(106476362861/500000000000 : ℚ)⟩, ⟨(3943101550603/10000000000000 : ℚ),(985775387651/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(5257210627/200000000000 : ℚ),(262860531351/10000000000000 : ℚ)⟩, ⟨(9802992377/125000000000 : ℚ),(784239390161/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-16066040353821/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-79027013821059/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4017639339147857/17870000000000000 : ℚ), (-2016852312289117/8215000000000000 : ℚ), (-337534842425111/296796875000000 : ℚ)]
          pairSlope := ![(-114319372263351/139609375000000 : ℚ), (-15996671639818587/19510625000000000 : ℚ), (634331717425111/296796875000000 : ℚ)]
          pairLower := ![(-961/1504 : ℚ), (-437/752 : ℚ), (10729/14528 : ℚ)]
          pairUpper := ![(-2057/6016 : ℚ), (-779/1912 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5906632483/125000000000 : ℚ),(472530598641/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(365865804727/2500000000000 : ℚ),(1463463218909/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(372987263273/1250000000000 : ℚ),(596779621237/2000000000000 : ℚ)⟩, ⟨(1154733365021/5000000000000 : ℚ),(2309466730043/10000000000000 : ℚ)⟩, ⟨(4411174295813/10000000000000 : ℚ),(2205587147907/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(551571036751/10000000000000 : ℚ),(34473189797/625000000000 : ℚ)⟩, ⟨(885388421503/10000000000000 : ℚ),(6917097043/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-6251876327029/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-30426843371353/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1996238682400243/8935000000000000 : ℚ), (-4009056686716171/16430000000000000 : ℚ), (-690131883156403/593593750000000 : ℚ)]
          pairSlope := ![(-112567848065439/139609375000000 : ℚ), (-7869346270293133/9755312500000000 : ℚ), (1283725633156403/593593750000000 : ℚ)]
          pairLower := ![(-961/1504 : ℚ), (-437/752 : ℚ), (10729/14528 : ℚ)]
          pairUpper := ![(-2057/6016 : ℚ), (-779/1912 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(223281297393/5000000000000 : ℚ),(446562594787/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1383038335061/10000000000000 : ℚ),(691519167531/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(583563018533/2000000000000 : ℚ),(1458907546333/5000000000000 : ℚ)⟩, ⟨(112381518083/500000000000 : ℚ),(2247630361661/10000000000000 : ℚ)⟩, ⟨(434482099931/1000000000000 : ℚ),(4344820999311/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(65344311941/1250000000000 : ℚ),(522754495529/10000000000000 : ℚ)⟩, ⟨(423259116529/5000000000000 : ℚ),(846518233059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11Data) reserveBounds (by decide +kernel)

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1,-1,1/2] : Fin 4 → ℝ) i) ((![1,1,-5/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![3/4,1,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,-5/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,1,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,-5/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace2Part005
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,3/4] : Fin 4 → ℝ) i) ((![0,1,1/2,1] : Fin 4 → ℝ) i)) →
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
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p))
      ∧ (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1,-1,1/2] : Fin 4 → ℝ) i) ((![1,1,-5/8,1] : Fin 4 → ℝ) i)) →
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
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p)) := by
  exact ⟨HlawkaHalfMinSixRelativeFace0Part010.checkedPacket, HlawkaHalfMinSixRelativeFace2Part005.checkedPacket⟩

#print axioms solution
