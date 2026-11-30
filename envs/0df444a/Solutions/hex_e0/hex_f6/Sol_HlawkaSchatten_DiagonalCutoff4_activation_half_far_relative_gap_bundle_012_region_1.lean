-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_012_region_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:19:40.849494+00:00
-- url     : https://prove2.me/submissions/85d54f3a-3a85-48d7-bc72-15b16ee23c41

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
namespace HlawkaHalfFarEta12CoverPart046
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 0 (15/16 : ℚ)) 3 (1/2 : ℚ)) 3 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 2 (-1/16 : ℚ)) 0 (31/32 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-5/32 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (-5/32 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 0 (61/64 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 0 (61/64 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-26899657801/8000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (10715343749829/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-127563535013/3158750000000000 : ℚ), (1494903485359/4905200000000000 : ℚ), (-3474446497121597/2762000000000000 : ℚ)]
        pairSlope := ![(-526034695987/19742187500000 : ℚ), (5167592954447/3832187500000000 : ℚ), (60364985501331/26972656250000 : ℚ)]
        pairLower := ![(-2/17 : ℚ), (-16/349 : ℚ), (491/576 : ℚ)]
        pairUpper := ![(-33/21760 : ℚ), (19/352 : ℚ), (1681/1792 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9889580073/5000000000000 : ℚ),(19779160147/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198432291663/10000000000000 : ℚ),(12402018229/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(30943461927/10000000000000 : ℚ),(3867932741/1250000000000 : ℚ)⟩, ⟨(151836197/625000000000 : ℚ),(2429379153/10000000000000 : ℚ)⟩, ⟨(3248997130853/5000000000000 : ℚ),(6497994261707/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(61129/2500000000000 : ℚ),(244517/10000000000000 : ℚ)⟩, ⟨(151018281/400000000000 : ℚ),(1887728513/5000000000000 : ℚ)⟩, ⟨(420717150389/500000000000 : ℚ),(8414343007781/10000000000000 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-246754827239/80000000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (3890136171559/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-183411965171/5054000000000000 : ℚ), (8045978444251/30657500000000000 : ℚ), (-17784659924906519/13810000000000000 : ℚ)]
        pairSlope := ![(-118163711469/4935546875000 : ℚ), (4531332319921/3832187500000000 : ℚ), (24458587259967/10789062500000 : ℚ)]
        pairLower := ![(-2/17 : ℚ), (-16/349 : ℚ), (491/576 : ℚ)]
        pairUpper := ![(-33/21760 : ℚ), (19/352 : ℚ), (1681/1792 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17625344801/10000000000000 : ℚ),(8812672401/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88412185717/5000000000000 : ℚ),(35364874287/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(13901701487/5000000000000 : ℚ),(1112136119/400000000000 : ℚ)⟩, ⟨(2082380211/10000000000000 : ℚ),(520595053/2500000000000 : ℚ)⟩, ⟨(161158153449/250000000000 : ℚ),(6446326137961/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(88373/5000000000000 : ℚ),(176747/10000000000000 : ℚ)⟩, ⟨(65254441/200000000000 : ℚ),(3262722051/10000000000000 : ℚ)⟩, ⟨(1677496771401/2000000000000 : ℚ),(4193741928503/5000000000000 : ℚ)⟩] }
    )
    (.split 1 (1/8 : ℚ)
      (.split 2 (-13/64 : ℚ)
        (.cell
          { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-703874830083/200000000000000 : ℚ)]
            slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (11027529656127/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9155022450553/16190000000000000 : ℚ), (768515311083/12785000000000000 : ℚ), (-3305169046391/2148437500000 : ℚ)]
            pairSlope := ![(-49369611363241/2023750000000000 : ℚ), (-1197370312591/399531250000000 : ℚ), (5453606546391/2148437500000 : ℚ)]
            pairLower := ![(-13/136 : ℚ), (-29/701 : ℚ), (713/768 : ℚ)]
            pairUpper := ![(-17/676 : ℚ), (1/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20702200883/10000000000000 : ℚ),(5175550221/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4084270243/200000000000 : ℚ),(204213512151/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17664119683/10000000000000 : ℚ),(4416029921/2500000000000 : ℚ)⟩, ⟨(368184873/2000000000000 : ℚ),(920462183/5000000000000 : ℚ)⟩, ⟨(4091065575601/5000000000000 : ℚ),(8182131151203/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(240063433/5000000000000 : ℚ),(480126867/10000000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-258488458323/80000000000000 : ℚ)]
            slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (4006856209631/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8201615343287/16190000000000000 : ℚ), (1300749570557/25570000000000000 : ℚ), (-3396199887029/2148437500000 : ℚ)]
            pairSlope := ![(-43980777873617/2023750000000000 : ℚ), (-256214917469/99882812500000 : ℚ), (5544637387029/2148437500000 : ℚ)]
            pairLower := ![(-13/136 : ℚ), (-29/701 : ℚ), (713/768 : ℚ)]
            pairUpper := ![(-17/676 : ℚ), (1/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18463461307/10000000000000 : ℚ),(4615865327/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18212982771/1000000000000 : ℚ),(182129827711/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15707686353/10000000000000 : ℚ),(7853843177/5000000000000 : ℚ)⟩, ⟨(6132393/39062500000 : ℚ),(1569892609/10000000000000 : ℚ)⟩, ⟨(1018973442207/1250000000000 : ℚ),(8151787537657/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(49921903/1250000000000 : ℚ),(15975009/400000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-276483895129877/200000000000000 : ℚ), (-17/10 : ℚ), (-61895168621/8000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (474075272569689/200000000000000 : ℚ), (27/10 : ℚ), (18108203400621/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(58451355555727/637085000000000000 : ℚ), (2169802304739/138910000000000000 : ℚ), (-45622126271/29541015625 : ℚ)]
            pairSlope := ![(-10805658374043/1990890625000000 : ℚ), (29106620193563/4340937500000000 : ℚ), (75163141896/29541015625 : ℚ)]
            pairLower := ![(-593/10880 : ℚ), (-13/5608 : ℚ), (11441/12288 : ℚ)]
            pairUpper := ![(5/338 : ℚ), (19/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(2032969817131/2500000000000 : ℚ),(325275170741/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11377788349/2500000000000 : ℚ),(45511153397/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8779171714253/10000000000000 : ℚ),(4389585857127/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(335337100011/10000000000000 : ℚ),(83834275003/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(60557743/156250000000 : ℚ),(3875695553/10000000000000 : ℚ)⟩, ⟨(192223/2500000000000 : ℚ),(768893/10000000000000 : ℚ)⟩, ⟨(8246193355759/10000000000000 : ℚ),(103077416947/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(114589261/10000000000000 : ℚ),(57294631/5000000000000 : ℚ)⟩, ⟨(151018281/400000000000 : ℚ),(1887728513/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-113411168941627/80000000000000 : ℚ), (-7/4 : ℚ), (-576604051489/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (192403555532529/80000000000000 : ℚ), (11/4 : ℚ), (6676303896383/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(50224359259329/637085000000000000 : ℚ), (1873838276067/138910000000000000 : ℚ), (-3281732493209/2067871093750 : ℚ)]
            pairSlope := ![(-9360670836777/1990890625000000 : ℚ), (12577236081003/2170468750000000 : ℚ), (5349603586959/2067871093750 : ℚ)]
            pairLower := ![(-593/10880 : ℚ), (-13/5608 : ℚ), (11441/12288 : ℚ)]
            pairUpper := ![(5/338 : ℚ), (19/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(8100797781543/10000000000000 : ℚ),(1012599722693/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10296500919/2500000000000 : ℚ),(41186003677/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8745616160569/10000000000000 : ℚ),(874561616057/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(151734179463/5000000000000 : ℚ),(303468358927/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1675486561/5000000000000 : ℚ),(3350973123/10000000000000 : ℚ)⟩, ⟨(70963/1250000000000 : ℚ),(113541/2000000000000 : ℚ)⟩, ⟨(4108399402173/5000000000000 : ℚ),(8216798804347/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(92821073/10000000000000 : ℚ),(46410537/5000000000000 : ℚ)⟩, ⟨(65254441/200000000000 : ℚ),(3262722051/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-953990917423/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (13354267588803/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(907938492018143/6004170000000000000 : ℚ), (30314212051549/115330000000000000 : ℚ), (-39289939568162399/26787500000000000 : ℚ)]
            pairSlope := ![(-18165711072503/1172689453125000 : ℚ), (20034190393/46132000000000 : ℚ), (64389397591701/26159667968750 : ℚ)]
            pairLower := ![(-1999/21856 : ℚ), (-16/349 : ℚ), (1067/1152 : ℚ)]
            pairUpper := ![(83/8704 : ℚ), (17/350 : ℚ), (27747/28672 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28058556393/10000000000000 : ℚ),(14029278197/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61825312911/2500000000000 : ℚ),(49460250329/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7840137999/5000000000000 : ℚ),(15680275999/10000000000000 : ℚ)⟩, ⟨(151836197/625000000000 : ℚ),(2429379153/10000000000000 : ℚ)⟩, ⟨(8130593321067/10000000000000 : ℚ),(2032648330267/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(8754067/2500000000000 : ℚ),(35016269/10000000000000 : ℚ)⟩, ⟨(1419705851/5000000000000 : ℚ),(2839411703/10000000000000 : ℚ)⟩, ⟨(4576323625547/5000000000000 : ℚ),(1830529450219/2000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-352318387033/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (4879675538551/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(803792597018389/6004170000000000000 : ℚ), (6505930184449/28832500000000000 : ℚ), (-20167786960166149/13393750000000000 : ℚ)]
            pairSlope := ![(-40304951302273/2931723632812500 : ℚ), (875828479659/2306600000000000 : ℚ), (32702016039651/13079833984375 : ℚ)]
            pairLower := ![(-1999/21856 : ℚ), (-16/349 : ℚ), (1067/1152 : ℚ)]
            pairUpper := ![(83/8704 : ℚ), (17/350 : ℚ), (27747/28672 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(786424971/312500000000 : ℚ),(25165599073/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22180343357/1000000000000 : ℚ),(221803433571/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3478210141/2500000000000 : ℚ),(2782568113/2000000000000 : ℚ)⟩, ⟨(2082380211/10000000000000 : ℚ),(520595053/2500000000000 : ℚ)⟩, ⟨(1619898605659/2000000000000 : ℚ),(1012436628537/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(3468549/1250000000000 : ℚ),(27748393/10000000000000 : ℚ)⟩, ⟨(610221381/2500000000000 : ℚ),(97635421/400000000000 : ℚ)⟩, ⟨(9137652267649/10000000000000 : ℚ),(182753045353/200000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-1185750043649/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (15313974022647/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(461383712075613/1871255000000000000 : ℚ), (30314212051549/115330000000000000 : ℚ), (-2682916936807/1660156250000 : ℚ)]
            pairSlope := ![(-62085695172663/5847671875000000 : ℚ), (20034190393/46132000000000 : ℚ), (4343073186807/1660156250000 : ℚ)]
            pairLower := ![(-3503/43712 : ℚ), (-16/349 : ℚ), (2219/2304 : ℚ)]
            pairUpper := ![(7/340 : ℚ), (17/350 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17437500641/5000000000000 : ℚ),(34875001283/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28359211153/1000000000000 : ℚ),(283592111531/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2194808011/2000000000000 : ℚ),(1371755007/1250000000000 : ℚ)⟩, ⟨(151836197/625000000000 : ℚ),(2429379153/10000000000000 : ℚ)⟩, ⟨(9034872625153/10000000000000 : ℚ),(4517436312577/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(279750989/10000000000000 : ℚ),(27975099/1000000000000 : ℚ)⟩, ⟨(1419705851/5000000000000 : ℚ),(2839411703/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-439676518579/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (5618337592373/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(404269641989467/1871255000000000000 : ℚ), (6505930184449/28832500000000000 : ℚ), (-1379630032823/830078125000 : ℚ)]
            pairSlope := ![(-109637521234133/11695343750000000 : ℚ), (875828479659/2306600000000000 : ℚ), (2209708157823/830078125000 : ℚ)]
            pairLower := ![(-3503/43712 : ℚ), (-16/349 : ℚ), (2219/2304 : ℚ)]
            pairUpper := ![(7/340 : ℚ), (17/350 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31405465611/10000000000000 : ℚ),(7851366403/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(255378981471/10000000000000 : ℚ),(7980593171/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(302279389/312500000000 : ℚ),(9672940449/10000000000000 : ℚ)⟩, ⟨(2082380211/10000000000000 : ℚ),(520595053/2500000000000 : ℚ)⟩, ⟨(9017907485411/10000000000000 : ℚ),(2254476871353/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(46076829/2000000000000 : ℚ),(115192073/5000000000000 : ℚ)⟩, ⟨(610221381/2500000000000 : ℚ),(97635421/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-479314347159/200000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (1731564930231/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-33335694720767/203830000000000000 : ℚ), (123273192889/429200000000000 : ℚ), (-574313130099337/460000000000000 : ℚ)]
        pairSlope := ![(-11251147300813/398105468750000 : ℚ), (-22464499981/8382812500000 : ℚ), (112070148376563/50312500000000 : ℚ)]
        pairLower := ![(-41/344 : ℚ), (-2/35 : ℚ), (707/832 : ℚ)]
        pairUpper := ![(-73/12544 : ℚ), (115/2816 : ℚ), (539/576 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14097480797/10000000000000 : ℚ),(7048740399/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40082521533/2500000000000 : ℚ),(160330086133/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(16024283599/5000000000000 : ℚ),(32048567199/10000000000000 : ℚ)⟩, ⟨(137609143/312500000000 : ℚ),(4403492577/10000000000000 : ℚ)⟩, ⟨(3221583858479/5000000000000 : ℚ),(6443167716959/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2307461/2500000000000 : ℚ),(1845969/2000000000000 : ℚ)⟩, ⟨(1777771799/10000000000000 : ℚ),(8888859/50000000000 : ℚ)⟩, ⟨(2089724187259/2500000000000 : ℚ),(8358896749037/10000000000000 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-174773615993/80000000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (124940725173/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-89991806263441/611490000000000000 : ℚ), (3982252589459/16095000000000000 : ℚ), (-587866120907223/460000000000000 : ℚ)]
        pairSlope := ![(-12139669369373/477726562500000 : ℚ), (-2362634197/1005937500000 : ℚ), (113505319751967/50312500000000 : ℚ)]
        pairLower := ![(-41/344 : ℚ), (-2/35 : ℚ), (707/832 : ℚ)]
        pairUpper := ![(-73/12544 : ℚ), (115/2816 : ℚ), (539/576 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(780239357/625000000000 : ℚ),(12483829713/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141978096787/10000000000000 : ℚ),(35494524197/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2881508393/1000000000000 : ℚ),(28815083931/10000000000000 : ℚ)⟩, ⟨(3816325121/10000000000000 : ℚ),(1908162561/5000000000000 : ℚ)⟩, ⟨(1278186529483/2000000000000 : ℚ),(798866580927/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(1427147/2000000000000 : ℚ),(891967/1250000000000 : ℚ)⟩, ⟨(757529023/5000000000000 : ℚ),(1515058047/10000000000000 : ℚ)⟩, ⟨(8331194523517/10000000000000 : ℚ),(4165597261759/5000000000000 : ℚ)⟩] }
    )
    (.split 0 (123/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-153939730439/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (2333209754241/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(224751194190811/2537982500000000000 : ℚ), (29839178629273/121174000000000000 : ℚ), (-9467957461199223/6460000000000000 : ℚ)]
            pairSlope := ![(-354115618404849/19827988281250000 : ℚ), (-3968229253021/2366679687500000 : ℚ), (124167173674923/50468750000000 : ℚ)]
            pairLower := ![(-11/114 : ℚ), (-12/233 : ℚ), (6279/6784 : ℚ)]
            pairUpper := ![(865/175616 : ℚ), (115/2816 : ℚ), (1115/1152 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22638195651/10000000000000 : ℚ),(5659548913/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216037940207/10000000000000 : ℚ),(13502371263/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18118287691/10000000000000 : ℚ),(4529571923/2500000000000 : ℚ)⟩, ⟨(1663023483/5000000000000 : ℚ),(3326046967/10000000000000 : ℚ)⟩, ⟨(811507500617/1000000000000 : ℚ),(8115075006171/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1470823/2500000000000 : ℚ),(5883293/10000000000000 : ℚ)⟩, ⟨(1777771799/10000000000000 : ℚ),(8888859/50000000000 : ℚ)⟩, ⟨(4578154583483/5000000000000 : ℚ),(9156309166967/10000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-283129703259/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (4245885690871/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(199777606643407/2537982500000000000 : ℚ), (128034373206029/605870000000000000 : ℚ), (-9719800265461427/6460000000000000 : ℚ)]
            pairSlope := ![(-315056882304423/19827988281250000 : ℚ), (-433322896127/295834960937500 : ℚ), (126122118271011/50468750000000 : ℚ)]
            pairLower := ![(-11/114 : ℚ), (-12/233 : ℚ), (6279/6784 : ℚ)]
            pairUpper := ![(865/175616 : ℚ), (115/2816 : ℚ), (1115/1152 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20223550231/10000000000000 : ℚ),(2527943779/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19299480413/1000000000000 : ℚ),(192994804131/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16119127963/10000000000000 : ℚ),(4029781991/2500000000000 : ℚ)⟩, ⟨(1433803539/5000000000000 : ℚ),(2867607079/10000000000000 : ℚ)⟩, ⟨(80837480739/100000000000 : ℚ),(8083748073901/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(451069/1000000000000 : ℚ),(4510691/10000000000000 : ℚ)⟩, ⟨(757529023/5000000000000 : ℚ),(1515058047/10000000000000 : ℚ)⟩, ⟨(1142671987509/1250000000000 : ℚ),(9141375900073/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-967924696137/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (2695349306511/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(5642431903547/26380000000000000 : ℚ), (29839178629273/121174000000000000 : ℚ), (-1991549604533/1232910156250 : ℚ)]
            pairSlope := ![(-42190967654829/3297500000000000 : ℚ), (-3968229253021/2366679687500000 : ℚ), (3224459760783/1232910156250 : ℚ)]
            pairLower := ![(-13/152 : ℚ), (-12/233 : ℚ), (13063/13568 : ℚ)]
            pairUpper := ![(43/2744 : ℚ), (115/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14234186707/5000000000000 : ℚ),(5693674683/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31196172529/1250000000000 : ℚ),(249569380233/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(817615999/625000000000 : ℚ),(2616371197/2000000000000 : ℚ)⟩, ⟨(1663023483/5000000000000 : ℚ),(3326046967/10000000000000 : ℚ)⟩, ⟨(9026578185423/10000000000000 : ℚ),(564161136589/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(13388371/1000000000000 : ℚ),(133883711/10000000000000 : ℚ)⟩, ⟨(1777771799/10000000000000 : ℚ),(8888859/50000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-357560270477/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (4925752075409/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(12420476069/65950000000000 : ℚ), (128034373206029/605870000000000000 : ℚ), (-16385621183551/9863281250000 : ℚ)]
            pairSlope := ![(-4667664764469/412187500000000 : ℚ), (-433322896127/295834960937500 : ℚ), (26248902433551/9863281250000 : ℚ)]
            pairLower := ![(-13/152 : ℚ), (-12/233 : ℚ), (13063/13568 : ℚ)]
            pairUpper := ![(43/2744 : ℚ), (115/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12770009659/5000000000000 : ℚ),(25540019319/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(223897821609/10000000000000 : ℚ),(22389782161/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11568428107/10000000000000 : ℚ),(2892107027/2500000000000 : ℚ)⟩, ⟨(1433803539/5000000000000 : ℚ),(2867607079/10000000000000 : ℚ)⟩, ⟨(1801895075973/2000000000000 : ℚ),(4504737689933/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21752639/2000000000000 : ℚ),(27190799/2500000000000 : ℚ)⟩, ⟨(757529023/5000000000000 : ℚ),(1515058047/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (-13/64 : ℚ)
        (.cell
          { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-451399496309/200000000000000 : ℚ)]
            slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (8336831836527/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10470177207613/16739000000000000 : ℚ), (-758842213327/18730000000000000 : ℚ), (-3736910097489/2441406250000 : ℚ)]
            pairSlope := ![(-266739590330551/10461875000000000 : ℚ), (-30784222007/3658203125000 : ℚ), (6178316347489/2441406250000 : ℚ)]
            pairLower := ![(-67/688 : ℚ), (-2/35 : ℚ), (1539/1664 : ℚ)]
            pairUpper := ![(-295/11024 : ℚ), (-5/1024 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3319113943/2500000000000 : ℚ),(13276455773/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(617543099/40000000000 : ℚ),(154385774751/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(371486623/200000000000 : ℚ),(18574331151/10000000000000 : ℚ)⟩, ⟨(137609143/312500000000 : ℚ),(4403492577/10000000000000 : ℚ)⟩, ⟨(8098979585387/10000000000000 : ℚ),(2024744896347/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(141952681/2500000000000 : ℚ),(22712429/400000000000 : ℚ)⟩, ⟨(229863/400000000000 : ℚ),(359161/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-32882431797/16000000000000 : ℚ)]
            slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (600874400181/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7513724345833/13391200000000000 : ℚ), (-329418800303/9365000000000000 : ℚ), (-7678969367349/4882812500000 : ℚ)]
            pairSlope := ![(-19030820168503/836950000000000 : ℚ), (-26683448183/3658203125000 : ℚ), (12561781867349/4882812500000 : ℚ)]
            pairLower := ![(-67/688 : ℚ), (-2/35 : ℚ), (1539/1664 : ℚ)]
            pairUpper := ![(-295/11024 : ℚ), (-5/1024 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(293593141/250000000000 : ℚ),(11743725641/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(136562363677/10000000000000 : ℚ),(68281181839/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2066557603/1250000000000 : ℚ),(661298433/400000000000 : ℚ)⟩, ⟨(3816325121/10000000000000 : ℚ),(1908162561/5000000000000 : ℚ)⟩, ⟨(8067418174253/10000000000000 : ℚ),(4033709087127/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(473781099/10000000000000 : ℚ),(4737811/100000000000 : ℚ)⟩, ⟨(275247/625000000000 : ℚ),(4403953/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-276483895129877/200000000000000 : ℚ), (-17/10 : ℚ), (-1133122066019/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (474075272569689/200000000000000 : ℚ), (27/10 : ℚ), (14882429826279/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(229896068748841/2634695000000000000 : ℚ), (449804647437/9111250000000000 : ℚ), (-7222881629707/4699707031250 : ℚ)]
            pairSlope := ![(-122403821000383/20583554687500000 : ℚ), (1274332543/711816406250 : ℚ), (11922588660957/4699707031250 : ℚ)]
            pairLower := ![(-619/11008 : ℚ), (-7/400 : ℚ), (24699/26624 : ℚ)]
            pairUpper := ![(73/5512 : ℚ), (193/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(2032969817131/2500000000000 : ℚ),(325275170741/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33327119587/10000000000000 : ℚ),(8331779897/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8779171714253/10000000000000 : ℚ),(4389585857127/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(137800276169/5000000000000 : ℚ),(275600552339/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2108249569/5000000000000 : ℚ),(4216499139/10000000000000 : ℚ)⟩, ⟨(180385959/10000000000000 : ℚ),(4509649/250000000000 : ℚ)⟩, ⟨(8165755590621/10000000000000 : ℚ),(4082877795311/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(85003509/10000000000000 : ℚ),(8500351/1000000000000 : ℚ)⟩, ⟨(1107173263/10000000000000 : ℚ),(69198329/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-113411168941627/80000000000000 : ℚ), (-7/4 : ℚ), (-419808956963/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (192403555532529/80000000000000 : ℚ), (11/4 : ℚ), (5455425749763/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(14141899025619/188192500000000000 : ℚ), (603120026041/14578000000000000 : ℚ), (-1484336439571/939941406250 : ℚ)]
            pairSlope := ![(-3032835137917/588101562500000 : ℚ), (1733531129/1138906250000 : ℚ), (2424277845821/939941406250 : ℚ)]
            pairLower := ![(-619/11008 : ℚ), (-7/400 : ℚ), (24699/26624 : ℚ)]
            pairUpper := ![(73/5512 : ℚ), (193/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(8100797781543/10000000000000 : ℚ),(1012599722693/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29986354067/10000000000000 : ℚ),(7496588517/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8745616160569/10000000000000 : ℚ),(874561616057/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61993474429/2500000000000 : ℚ),(247973897717/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(228208147/625000000000 : ℚ),(3651330353/10000000000000 : ℚ)⟩, ⟨(36837881/2500000000000 : ℚ),(5894061/400000000000 : ℚ)⟩, ⟨(8135170887829/10000000000000 : ℚ),(813517088783/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(68475867/10000000000000 : ℚ),(17118967/2500000000000 : ℚ)⟩, ⟨(935320219/10000000000000 : ℚ),(46766011/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 0 cell000Proof cell001Proof

private def cell01Data : CertificateTree :=
  (.split 0 (61/64 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-2834867013679/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (26511092023131/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(4904057367559/12350000000000000 : ℚ), (-74508315416531/60250000000000000 : ℚ), (-6618571385074721/5134000000000000 : ℚ)]
          pairSlope := ![(165570097211/19296875000000 : ℚ), (77024178976921/1882812500000000 : ℚ), (28479507946029/12534179687500 : ℚ)]
          pairLower := ![(-23/680 : ℚ), (91/2792 : ℚ), (3979/4608 : ℚ)]
          pairUpper := ![(51/640 : ℚ), (23/176 : ℚ), (845/896 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83378441577/10000000000000 : ℚ),(41689220789/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15342067143/312500000000 : ℚ),(490946148577/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(267196707/2500000000000 : ℚ),(1068786829/10000000000000 : ℚ)⟩, ⟨(30219701/312500000000 : ℚ),(967030433/10000000000000 : ℚ)⟩, ⟨(420519348517/625000000000 : ℚ),(6728309576273/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10808204311/10000000000000 : ℚ),(1351025539/1250000000000 : ℚ)⟩, ⟨(4109424011/1000000000000 : ℚ),(41094240111/10000000000000 : ℚ)⟩, ⟨(2134133075751/2500000000000 : ℚ),(1707306460601/2000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-213654872051/16000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (9884564371187/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(21435788297/61750000000000 : ℚ), (-33885187461211/30125000000000000 : ℚ), (-33893615192025487/25670000000000000 : ℚ)]
          pairSlope := ![(29314045931/3859375000000 : ℚ), (139370002044779/3765625000000000 : ℚ), (28860905532249/12534179687500 : ℚ)]
          pairLower := ![(-23/680 : ℚ), (91/2792 : ℚ), (3979/4608 : ℚ)]
          pairUpper := ![(51/640 : ℚ), (23/176 : ℚ), (845/896 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15261062289/2000000000000 : ℚ),(38152655723/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112324595127/2500000000000 : ℚ),(449298380509/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(902302247/10000000000000 : ℚ),(112787781/1250000000000 : ℚ)⟩, ⟨(814885219/10000000000000 : ℚ),(40744261/500000000000 : ℚ)⟩, ⟨(3339558406333/5000000000000 : ℚ),(6679116812667/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4762040231/5000000000000 : ℚ),(9524080463/10000000000000 : ℚ)⟩, ⟨(927965267/250000000000 : ℚ),(37118610681/10000000000000 : ℚ)⟩, ⟨(4255777629579/5000000000000 : ℚ),(8511555259159/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-3680861329791/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (31249147467969/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(752227257583/3085000000000000 : ℚ), (-74508315416531/60250000000000000 : ℚ), (-32079857369/20751953125 : ℚ)]
          pairSlope := ![(42212163939/2410156250000 : ℚ), (77024178976921/1882812500000000 : ℚ), (52831810494/20751953125 : ℚ)]
          pairLower := ![(-73/5440 : ℚ), (91/2792 : ℚ), (8587/9216 : ℚ)]
          pairUpper := ![(1/10 : ℚ), (23/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21652125469/2000000000000 : ℚ),(54130313673/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(578687916073/10000000000000 : ℚ),(289343958037/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(88075413/10000000000000 : ℚ),(44037707/5000000000000 : ℚ)⟩, ⟨(30219701/312500000000 : ℚ),(967030433/10000000000000 : ℚ)⟩, ⟨(8262420454863/10000000000000 : ℚ),(516401278429/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(19952623149/10000000000000 : ℚ),(399052463/200000000000 : ℚ)⟩, ⟨(4109424011/1000000000000 : ℚ),(41094240111/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-1393798142391/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (11707614148109/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1336766417341/6170000000000000 : ℚ), (-33885187461211/30125000000000000 : ℚ), (-1951602352037/1228515625000 : ℚ)]
          pairSlope := ![(150550274109/9640625000000 : ℚ), (139370002044779/3765625000000000 : ℚ), (3180117977037/1228515625000 : ℚ)]
          pairLower := ![(-73/5440 : ℚ), (91/2792 : ℚ), (8587/9216 : ℚ)]
          pairUpper := ![(1/10 : ℚ), (23/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99557010169/10000000000000 : ℚ),(9955701017/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(532164279459/10000000000000 : ℚ),(26608213973/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(35498573/5000000000000 : ℚ),(70997147/10000000000000 : ℚ)⟩, ⟨(814885219/10000000000000 : ℚ),(40744261/500000000000 : ℚ)⟩, ⟨(4116633895267/5000000000000 : ℚ),(1646653558107/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(177827941/100000000000 : ℚ),(17782794101/10000000000000 : ℚ)⟩, ⟨(927965267/250000000000 : ℚ),(37118610681/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-2372681529607/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (23700717974691/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(28488017461063/74827500000000000 : ℚ), (-27104179282999/39615000000000000 : ℚ), (-30657381987660799/23945000000000000 : ℚ)]
          pairSlope := ![(693280931609/93534375000000 : ℚ), (401556027103/12379687500000 : ℚ), (5290299299961/2338378906250 : ℚ)]
          pairLower := ![(-97/2752 : ℚ), (31/1400 : ℚ), (5731/6656 : ℚ)]
          pairUpper := ![(475/6272 : ℚ), (167/1408 : ℚ), (271/288 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69784750869/10000000000000 : ℚ),(6978475087/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109725546179/2500000000000 : ℚ),(438902184717/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1194628641/10000000000000 : ℚ),(597314321/5000000000000 : ℚ)⟩, ⟨(340510789/10000000000000 : ℚ),(34051079/1000000000000 : ℚ)⟩, ⟨(6676458548337/10000000000000 : ℚ),(3338229274169/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2355138329/2500000000000 : ℚ),(9420553317/10000000000000 : ℚ)⟩, ⟨(31630590823/10000000000000 : ℚ),(3953823853/1250000000000 : ℚ)⟩, ⟨(8485107881657/10000000000000 : ℚ),(4242553940829/5000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-891165176661/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (1761530059663/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(6623569666963/19954000000000000 : ℚ), (-146901775098937/237690000000000000 : ℚ), (-62790455434346927/47890000000000000 : ℚ)]
          pairSlope := ![(638208237247/97431640625000 : ℚ), (433524187019/14855625000000 : ℚ), (13401174525453/5845947265625 : ℚ)]
          pairLower := ![(-97/2752 : ℚ), (31/1400 : ℚ), (5731/6656 : ℚ)]
          pairUpper := ![(475/6272 : ℚ), (167/1408 : ℚ), (271/288 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31827327737/5000000000000 : ℚ),(2546186219/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12510866901/312500000000 : ℚ),(400347740833/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(101062279/1000000000000 : ℚ),(1010622791/10000000000000 : ℚ)⟩, ⟨(140722183/5000000000000 : ℚ),(281444367/10000000000000 : ℚ)⟩, ⟨(331334772507/500000000000 : ℚ),(6626695450141/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4140099647/5000000000000 : ℚ),(1656039859/2000000000000 : ℚ)⟩, ⟨(28432365601/10000000000000 : ℚ),(14216182801/5000000000000 : ℚ)⟩, ⟨(2114833675371/2500000000000 : ℚ),(1691866940297/2000000000000 : ℚ)⟩] }
      )
      (.split 0 (123/128 : ℚ)
        (.split 3 (15/16 : ℚ)
          (.cell
            { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-122092161481/8000000000000 : ℚ)]
              slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (27773821722249/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(245029551989003/1249532500000000000 : ℚ), (-260457268541363/299350000000000000 : ℚ), (-35621391616503333/24021250000000000 : ℚ)]
              pairSlope := ![(50878071344331/3904789062500000 : ℚ), (79524006307999/2338671875000000 : ℚ), (465103077229809/187666015625000 : ℚ)]
              pairLower := ![(-13/912 : ℚ), (51/1864 : ℚ), (50535/54272 : ℚ)]
              pairUpper := ![(7517/87808 : ℚ), (167/1408 : ℚ), (559/576 : ℚ)]
              anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44886824073/5000000000000 : ℚ),(89773648147/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(514330031893/10000000000000 : ℚ),(257165015947/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(103671883/10000000000000 : ℚ),(25917971/2500000000000 : ℚ)⟩, ⟨(12057729/200000000000 : ℚ),(602886451/10000000000000 : ℚ)⟩, ⟨(4123959604561/5000000000000 : ℚ),(8247919209123/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(3278825197/2500000000000 : ℚ),(13115300789/10000000000000 : ℚ)⟩, ⟨(31630590823/10000000000000 : ℚ),(3953823853/1250000000000 : ℚ)⟩, ⟨(9222978071239/10000000000000 : ℚ),(230574451781/250000000000 : ℚ)⟩] }
            { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-230357446051/16000000000000 : ℚ)]
              slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (2073910018939/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(863402264102081/4998130000000000000 : ℚ), (-7362908206263/9354687500000000 : ℚ), (-292614259473327689/192170000000000000 : ℚ)]
              pairSlope := ![(45024897421959/3904789062500000 : ℚ), (35790704179219/1169335937500000 : ℚ), (236263555037349/93833007812500 : ℚ)]
              pairLower := ![(-13/912 : ℚ), (51/1864 : ℚ), (50535/54272 : ℚ)]
              pairUpper := ![(7517/87808 : ℚ), (167/1408 : ℚ), (559/576 : ℚ)]
              anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16454103289/2000000000000 : ℚ),(41135258223/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(235671593061/5000000000000 : ℚ),(471343186123/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(20955519/2500000000000 : ℚ),(83822077/10000000000000 : ℚ)⟩, ⟨(20144279/400000000000 : ℚ),(7868859/156250000000 : ℚ)⟩, ⟨(2054637588853/2500000000000 : ℚ),(8218550355413/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(11598552121/10000000000000 : ℚ),(5799276061/5000000000000 : ℚ)⟩, ⟨(28432365601/10000000000000 : ℚ),(14216182801/5000000000000 : ℚ)⟩, ⟨(4604586613843/5000000000000 : ℚ),(9209173227687/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-3473439713781/200000000000000 : ℚ)]
              slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (30128533829397/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(15173114648531/207695000000000000 : ℚ), (-260457268541363/299350000000000000 : ℚ), (-29589871343861/18247070312500 : ℚ)]
              pairSlope := ![(114745325846641/6490468750000000 : ℚ), (79524006307999/2338671875000000 : ℚ), (47836941656361/18247070312500 : ℚ)]
              pairLower := ![(-5/1216 : ℚ), (51/1864 : ℚ), (104807/108544 : ℚ)]
              pairUpper := ![(131/1372 : ℚ), (167/1408 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5107999579/500000000000 : ℚ),(102159991581/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111587162331/2000000000000 : ℚ),(69741976457/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(903313/2500000000000 : ℚ),(3613253/10000000000000 : ℚ)⟩, ⟨(12057729/200000000000 : ℚ),(602886451/10000000000000 : ℚ)⟩, ⟨(4548708097581/5000000000000 : ℚ),(9097416195163/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(704427641/400000000000 : ℚ),(8805345513/5000000000000 : ℚ)⟩, ⟨(31630590823/10000000000000 : ℚ),(3953823853/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1313843735551/80000000000000 : ℚ)]
              slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (11275654219247/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(13482512769807/207695000000000000 : ℚ), (-7362908206263/9354687500000000 : ℚ), (-15216881249811/9123535156250 : ℚ)]
              pairSlope := ![(25508436492273/1622617187500000 : ℚ), (35790704179219/1169335937500000 : ℚ), (24340416406061/9123535156250 : ℚ)]
              pairLower := ![(-5/1216 : ℚ), (51/1864 : ℚ), (104807/108544 : ℚ)]
              pairUpper := ![(131/1372 : ℚ), (167/1408 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93845981109/10000000000000 : ℚ),(9384598111/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(256264868619/5000000000000 : ℚ),(512529737239/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(549073/2000000000000 : ℚ),(1372683/5000000000000 : ℚ)⟩, ⟨(20144279/400000000000 : ℚ),(7868859/156250000000 : ℚ)⟩, ⟨(363259748821/400000000000 : ℚ),(4540746860263/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(15659296841/10000000000000 : ℚ),(7829648421/5000000000000 : ℚ)⟩, ⟨(28432365601/10000000000000 : ℚ),(14216182801/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.split 3 (15/16 : ℚ)
          (.cell
            { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2800333567823/200000000000000 : ℚ)]
              slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (5261458413483/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(739817041061123/3739035000000000000 : ℚ), (-140429052625143/222815000000000000 : ℚ), (-82337569092501359/55618000000000000 : ℚ)]
              pairSlope := ![(359899542984241/29211210937500000 : ℚ), (2088937513201/69629687500000 : ℚ), (672339311855341/271572265625000 : ℚ)]
              pairLower := ![(-83/5504 : ℚ), (31/1400 : ℚ), (12387/13312 : ℚ)]
              pairUpper := ![(14731/176384 : ℚ), (317/2816 : ℚ), (1645/1696 : ℚ)]
              anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82362751993/10000000000000 : ℚ),(41181375997/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243586037661/5000000000000 : ℚ),(487172075323/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(120692171/10000000000000 : ℚ),(30173043/2500000000000 : ℚ)⟩, ⟨(340510789/10000000000000 : ℚ),(34051079/1000000000000 : ℚ)⟩, ⟨(1646575439019/2000000000000 : ℚ),(1029109649387/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(6134189927/5000000000000 : ℚ),(2453675971/2000000000000 : ℚ)⟩, ⟨(13734784701/5000000000000 : ℚ),(27469569403/10000000000000 : ℚ)⟩, ⟨(2302174056341/2500000000000 : ℚ),(1841739245073/2000000000000 : ℚ)⟩] }
            { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-1055021495231/80000000000000 : ℚ)]
              slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (9806352278283/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(650681574216461/3739035000000000000 : ℚ), (-10124956804827/17825200000000000 : ℚ), (-105679104674160587/69522500000000000 : ℚ)]
              pairSlope := ![(318143993118211/29211210937500000 : ℚ), (468664687029/17407421875000 : ℚ), (85381249298488/33946533203125 : ℚ)]
              pairLower := ![(-83/5504 : ℚ), (31/1400 : ℚ), (12387/13312 : ℚ)]
              pairUpper := ![(14731/176384 : ℚ), (317/2816 : ℚ), (1645/1696 : ℚ)]
              anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75358678229/10000000000000 : ℚ),(7535867823/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3482369417/78125000000 : ℚ),(445743285377/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(97858619/10000000000000 : ℚ),(4892931/500000000000 : ℚ)⟩, ⟨(140722183/5000000000000 : ℚ),(281444367/10000000000000 : ℚ)⟩, ⟨(8203284596371/10000000000000 : ℚ),(2050821149093/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(2709042853/2500000000000 : ℚ),(10836171413/10000000000000 : ℚ)⟩, ⟨(12313830937/5000000000000 : ℚ),(39404259/16000000000 : ℚ)⟩, ⟨(9194648884307/10000000000000 : ℚ),(2298662221077/2500000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-3197654100299/200000000000000 : ℚ)]
              slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (28599371327457/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(630430049286021/7451590000000000000 : ℚ), (-140429052625143/222815000000000000 : ℚ), (-3660508423877/2258300781250 : ℚ)]
              pairSlope := ![(15291232827078/909617919921875 : ℚ), (2088937513201/69629687500000 : ℚ), (5918809205127/2258300781250 : ℚ)]
              pairLower := ![(-55/11008 : ℚ), (31/1400 : ℚ), (25699/26624 : ℚ)]
              pairUpper := ![(257/2756 : ℚ), (317/2816 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94048650007/10000000000000 : ℚ),(11756081251/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105923597509/2000000000000 : ℚ),(264808993773/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(3057289/5000000000000 : ℚ),(6114579/10000000000000 : ℚ)⟩, ⟨(340510789/10000000000000 : ℚ),(34051079/1000000000000 : ℚ)⟩, ⟨(9089413968441/10000000000000 : ℚ),(4544706984221/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(8261055913/5000000000000 : ℚ),(16522111827/10000000000000 : ℚ)⟩, ⟨(13734784701/5000000000000 : ℚ),(27469569403/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1207675048773/80000000000000 : ℚ)]
              slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (10686977610089/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(559388928873979/7451590000000000000 : ℚ), (-10124956804827/17825200000000000 : ℚ), (-3764874586557/2258300781250 : ℚ)]
              pairSlope := ![(434607344670941/29107773437500000 : ℚ), (468664687029/17407421875000 : ℚ), (6023175367807/2258300781250 : ℚ)]
              pairLower := ![(-55/11008 : ℚ), (31/1400 : ℚ), (25699/26624 : ℚ)]
              pairUpper := ![(257/2756 : ℚ), (317/2816 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43131251741/5000000000000 : ℚ),(86262503483/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(485771709549/10000000000000 : ℚ),(9715434191/200000000000 : ℚ)⟩]
              lowerPowers := ![⟨(938273/2000000000000 : ℚ),(2345683/5000000000000 : ℚ)⟩, ⟨(140722183/5000000000000 : ℚ),(281444367/10000000000000 : ℚ)⟩, ⟨(9073357635721/10000000000000 : ℚ),(4536678817861/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(3668497787/2500000000000 : ℚ),(14673991149/10000000000000 : ℚ)⟩, ⟨(12313830937/5000000000000 : ℚ),(39404259/16000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (7/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (7/8 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-543393967537/200000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (9369578724129/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(468464273786561/2341850000000000000 : ℚ), (33004596469/92500000000000 : ℚ), (-874411310287697/710000000000000 : ℚ)]
        pairSlope := ![(-213867526103551/9147851562500000 : ℚ), (-40540892229/11562500000000 : ℚ), (13783265164571/6240234375000 : ℚ)]
        pairLower := ![(-317/2768 : ℚ), (-11/174 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(93/11008 : ℚ), (5/116 : ℚ), (6687/7168 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7991087757/5000000000000 : ℚ),(3196435103/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(173510717113/10000000000000 : ℚ),(86755358557/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3596843893/1250000000000 : ℚ),(5754950229/2000000000000 : ℚ)⟩, ⟨(5784652563/10000000000000 : ℚ),(1446163141/2500000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5050347/2000000000000 : ℚ),(3156467/1250000000000 : ℚ)⟩, ⟨(2056754427/10000000000000 : ℚ),(514188607/2500000000000 : ℚ)⟩, ⟨(8289913169541/10000000000000 : ℚ),(4144956584771/5000000000000 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-198600076287/80000000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (677632864623/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(209877929317183/1170925000000000000 : ℚ), (1543875631/5000000000000 : ℚ), (-178964767385293/142000000000000 : ℚ)]
        pairSlope := ![(-191927018728901/9147851562500000 : ℚ), (-7715159043/2500000000000 : ℚ), (1744543941371/780029296875 : ℚ)]
        pairLower := ![(-317/2768 : ℚ), (-11/174 : ℚ), (27/32 : ℚ)]
        pairUpper := ![(93/11008 : ℚ), (5/116 : ℚ), (6687/7168 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14185719733/10000000000000 : ℚ),(7092859867/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9625466827/625000000000 : ℚ),(154007469233/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(25819999837/10000000000000 : ℚ),(12909999919/5000000000000 : ℚ)⟩, ⟨(5038711019/10000000000000 : ℚ),(251935551/500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(9944889/5000000000000 : ℚ),(19889779/10000000000000 : ℚ)⟩, ⟨(878775713/5000000000000 : ℚ),(1757551427/10000000000000 : ℚ)⟩, ⟨(516323230511/625000000000 : ℚ),(8261171688177/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-2531299281607/200000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (24686336398419/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(498076880238673/1140520000000000000 : ℚ), (-736544266163/1450000000000000 : ℚ), (-312951105104281/247500000000000 : ℚ)]
        pairSlope := ![(101601917874329/8910312500000000 : ℚ), (24748113987/781250000000 : ℚ), (6511353604441/2900390625000 : ℚ)]
        pairLower := ![(-685/22144 : ℚ), (23/1392 : ℚ), (219/256 : ℚ)]
        pairUpper := ![(489/5504 : ℚ), (7/58 : ℚ), (3363/3584 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74449978869/10000000000000 : ℚ),(7444997887/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114288594437/2500000000000 : ℚ),(457154377749/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(839794733/10000000000000 : ℚ),(419897367/5000000000000 : ℚ)⟩, ⟨(19308531/1250000000000 : ℚ),(154468249/10000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩]
        upperPowers := ![⟨(3624450561/2500000000000 : ℚ),(2899560449/2000000000000 : ℚ)⟩, ⟨(8287988391/2500000000000 : ℚ),(6630390713/2000000000000 : ℚ)⟩, ⟨(8421102219677/10000000000000 : ℚ),(4210551109839/5000000000000 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-951881090129/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (9184925722841/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(219029746486741/570260000000000000 : ℚ), (-664856764847/1450000000000000 : ℚ), (-427213632270181/330000000000000 : ℚ)]
        pairSlope := ![(45151628807363/4455156250000000 : ℚ), (89100053697/3125000000000 : ℚ), (2198746398163/966796875000 : ℚ)]
        pairLower := ![(-685/22144 : ℚ), (23/1392 : ℚ), (219/256 : ℚ)]
        pairUpper := ![(489/5504 : ℚ), (7/58 : ℚ), (3363/3584 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16997876609/2500000000000 : ℚ),(67991506437/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83499324753/2000000000000 : ℚ),(208748311883/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(17645537/250000000000 : ℚ),(705821481/10000000000000 : ℚ)⟩, ⟨(125818253/10000000000000 : ℚ),(62909127/5000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(6422493857/5000000000000 : ℚ),(2568997543/2000000000000 : ℚ)⟩, ⟨(3728229519/1250000000000 : ℚ),(29825836153/10000000000000 : ℚ)⟩, ⟨(2098586578777/2500000000000 : ℚ),(8394346315109/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/32 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (-5/32 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (61/64 : ℚ)
    (.split 0 (121/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-1003868550427/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (2757943825767/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1064452759419489/3957317500000000000 : ℚ), (968177020259/3755000000000000 : ℚ), (-1549433894764483/1065000000000000 : ℚ)]
            pairSlope := ![(-92678642358837/7729135742187500 : ℚ), (-1136021248761/938750000000000 : ℚ), (1273532810893/520019531250 : ℚ)]
            pairLower := ![(-1859/21856 : ℚ), (-7/138 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(445/22016 : ℚ), (5/116 : ℚ), (13855/14336 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29525545599/10000000000000 : ℚ),(9226733/3125000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63841292263/2500000000000 : ℚ),(255365169053/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12888830459/10000000000000 : ℚ),(644441523/500000000000 : ℚ)⟩, ⟨(3192207949/10000000000000 : ℚ),(63844159/200000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(266181767/10000000000000 : ℚ),(33272721/1250000000000 : ℚ)⟩, ⟨(2056754427/10000000000000 : ℚ),(514188607/2500000000000 : ℚ)⟩, ⟨(9119731497747/10000000000000 : ℚ),(2279932874437/2500000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-371088743589/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (5043547960803/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3743325749792367/15829270000000000000 : ℚ), (1662358323677/7510000000000000 : ℚ), (-1590433088729653/1065000000000000 : ℚ)]
            pairSlope := ![(-82053966015099/7729135742187500 : ℚ), (-4965339429/4693750000000 : ℚ), (1293410324857/520019531250 : ℚ)]
            pairLower := ![(-1859/21856 : ℚ), (-7/138 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(445/22016 : ℚ), (5/116 : ℚ), (13855/14336 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13253169413/5000000000000 : ℚ),(26506338827/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57313045009/2500000000000 : ℚ),(229252180037/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(356081137/312500000000 : ℚ),(2278919277/2000000000000 : ℚ)⟩, ⟨(1375061513/5000000000000 : ℚ),(2750123027/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2190077/100000000000 : ℚ),(219007701/10000000000000 : ℚ)⟩, ⟨(878775713/5000000000000 : ℚ),(1757551427/10000000000000 : ℚ)⟩, ⟨(9104183004407/10000000000000 : ℚ),(1138022875551/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-50322301899/8000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (15895493672193/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(322221629232881/989165000000000000 : ℚ), (968177020259/3755000000000000 : ℚ), (-314681853361/195312500000 : ℚ)]
            pairSlope := ![(-113056973355973/15455703125000000 : ℚ), (-1136021248761/938750000000000 : ℚ), (509994353361/195312500000 : ℚ)]
            pairLower := ![(-3203/43712 : ℚ), (-7/138 : ℚ), (123/128 : ℚ)]
            pairUpper := ![(11/344 : ℚ), (5/116 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37001692571/10000000000000 : ℚ),(9250423143/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(294360993929/10000000000000 : ℚ),(29436099393/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1723502431/2000000000000 : ℚ),(2154378039/2500000000000 : ℚ)⟩, ⟨(3192207949/10000000000000 : ℚ),(63844159/200000000000 : ℚ)⟩, ⟨(8980011293277/10000000000000 : ℚ),(4490005646639/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(918443521/10000000000000 : ℚ),(459221761/5000000000000 : ℚ)⟩, ⟨(2056754427/10000000000000 : ℚ),(514188607/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-466999797961/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (5838079544363/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(280495900638383/989165000000000000 : ℚ), (1662358323677/7510000000000000 : ℚ), (-323618366037/195312500000 : ℚ)]
            pairSlope := ![(-199376589055809/30911406250000000 : ℚ), (-4965339429/4693750000000 : ℚ), (518930866037/195312500000 : ℚ)]
            pairLower := ![(-3203/43712 : ℚ), (-7/138 : ℚ), (123/128 : ℚ)]
            pairUpper := ![(11/344 : ℚ), (5/116 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4169641053/1250000000000 : ℚ),(1334285137/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16585453251/625000000000 : ℚ),(265367252017/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3780939447/5000000000000 : ℚ),(1512375779/2000000000000 : ℚ)⟩, ⟨(1375061513/5000000000000 : ℚ),(2750123027/10000000000000 : ℚ)⟩, ⟨(358485530717/400000000000 : ℚ),(4481069133963/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(773204133/10000000000000 : ℚ),(386602067/5000000000000 : ℚ)⟩, ⟨(878775713/5000000000000 : ℚ),(1757551427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-174708490291/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (12633692528781/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(70125071170551/299855000000000000 : ℚ), (221018115458251/894750000000000000 : ℚ), (-36277319027840587/24945000000000000 : ℚ)]
            pairSlope := ![(-7721616408121/585654296875000 : ℚ), (-302389133054527/111843750000000000 : ℚ), (11928706391107/4872070312500 : ℚ)]
            pairLower := ![(-137/1568 : ℚ), (-19/346 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(195/11776 : ℚ), (211/5576 : ℚ), (108829/112640 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25692425041/10000000000000 : ℚ),(12846212521/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(233957269051/10000000000000 : ℚ),(58489317263/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13858338777/10000000000000 : ℚ),(6929169389/5000000000000 : ℚ)⟩, ⟨(988710769/2500000000000 : ℚ),(3954843077/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(155381531/10000000000000 : ℚ),(38845383/2500000000000 : ℚ)⟩, ⟨(1447075409/10000000000000 : ℚ),(144707541/1000000000000 : ℚ)⟩, ⟨(911255979929/1000000000000 : ℚ),(9112559799291/10000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-322082079519/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (921770165679/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(123603848839043/599710000000000000 : ℚ), (47485869055813/223687500000000000 : ℚ), (-37236965769808541/24945000000000000 : ℚ)]
            pairSlope := ![(-6841790052629/585654296875000 : ℚ), (-264331133795029/111843750000000000 : ℚ), (6057399812167/2436035156250 : ℚ)]
            pairLower := ![(-137/1568 : ℚ), (-19/346 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(195/11776 : ℚ), (211/5576 : ℚ), (108829/112640 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23005862821/10000000000000 : ℚ),(11502931411/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13093326217/625000000000 : ℚ),(209493219473/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(383380413/312500000000 : ℚ),(12268173217/10000000000000 : ℚ)⟩, ⟨(27365483/80000000000 : ℚ),(53448209/156250000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(63287981/5000000000000 : ℚ),(126575963/10000000000000 : ℚ)⟩, ⟨(614269783/5000000000000 : ℚ),(1228539567/10000000000000 : ℚ)⟩, ⟨(1819378200699/2000000000000 : ℚ),(1137111375437/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-1103793089549/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (14638715657379/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(118799997903649/393197500000000000 : ℚ), (221018115458251/894750000000000000 : ℚ), (-314681853361/195312500000 : ℚ)]
            pairSlope := ![(-103916693850459/12287421875000000 : ℚ), (-302389133054527/111843750000000000 : ℚ), (509994353361/195312500000 : ℚ)]
            pairLower := ![(-1663/21952 : ℚ), (-19/346 : ℚ), (123/128 : ℚ)]
            pairUpper := ![(31/1104 : ℚ), (211/5576 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4058062829/1250000000000 : ℚ),(32464502633/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67771831747/2500000000000 : ℚ),(271087326989/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1885641009/2000000000000 : ℚ),(4714102523/5000000000000 : ℚ)⟩, ⟨(988710769/2500000000000 : ℚ),(3954843077/10000000000000 : ℚ)⟩, ⟨(8980011293277/10000000000000 : ℚ),(4490005646639/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(646636291/10000000000000 : ℚ),(161659073/2500000000000 : ℚ)⟩, ⟨(1447075409/10000000000000 : ℚ),(144707541/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-408744353581/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (5363482563021/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(414526109715243/1572790000000000000 : ℚ), (47485869055813/223687500000000000 : ℚ), (-323618366037/195312500000 : ℚ)]
            pairSlope := ![(-36665843223387/4914968750000000 : ℚ), (-264331133795029/111843750000000000 : ℚ), (518930866037/195312500000 : ℚ)]
            pairLower := ![(-1663/21952 : ℚ), (-19/346 : ℚ), (123/128 : ℚ)]
            pairUpper := ![(31/1104 : ℚ), (211/5576 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14598012627/5000000000000 : ℚ),(5839205051/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48758932391/2000000000000 : ℚ),(60948665489/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8287049381/10000000000000 : ℚ),(4143524691/5000000000000 : ℚ)⟩, ⟨(27365483/80000000000 : ℚ),(53448209/156250000000 : ℚ)⟩, ⟨(358485530717/400000000000 : ℚ),(4481069133963/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(67606697/1250000000000 : ℚ),(540853577/10000000000000 : ℚ)⟩, ⟨(614269783/5000000000000 : ℚ),(1228539567/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (123/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-754416244611/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (11519666490177/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(6080799130651953/31306205000000000000 : ℚ), (207479600073731/888130000000000000 : ℚ), (-5894735971887517/4055000000000000 : ℚ)]
            pairSlope := ![(-44054862071987/3057246582031250 : ℚ), (-233167909084989/55508125000000000 : ℚ), (2423237149314/989990234375 : ℚ)]
            pairLower := ![(-1977/22048 : ℚ), (-41/694 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(1145/88576 : ℚ), (91/2792 : ℚ), (17803/18432 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(887548523/400000000000 : ℚ),(5547178269/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8533086289/400000000000 : ℚ),(106663578613/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2972700541/2000000000000 : ℚ),(7431751353/5000000000000 : ℚ)⟩, ⟨(2408883779/5000000000000 : ℚ),(4817767559/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15923973/2000000000000 : ℚ),(39809933/5000000000000 : ℚ)⟩, ⟨(30219701/312500000000 : ℚ),(967030433/10000000000000 : ℚ)⟩, ⟨(9105126234137/10000000000000 : ℚ),(4552563117069/5000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-277405104631/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (4191052732889/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(2148889258874997/12522482000000000000 : ℚ), (44676457337059/222032500000000000 : ℚ), (-6050622931020171/4055000000000000 : ℚ)]
            pairSlope := ![(-390698323506621/30572465820312500 : ℚ), (-50975778129433/13877031250000000 : ℚ), (4922042725089/1979980468750 : ℚ)]
            pairLower := ![(-1977/22048 : ℚ), (-41/694 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(1145/88576 : ℚ), (91/2792 : ℚ), (17803/18432 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19814650329/10000000000000 : ℚ),(1981465033/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190502396949/10000000000000 : ℚ),(3810047939/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(823442081/625000000000 : ℚ),(13175073297/10000000000000 : ℚ)⟩, ⟨(4182318107/10000000000000 : ℚ),(1045579527/2500000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(16015331/2500000000000 : ℚ),(2562453/400000000000 : ℚ)⟩, ⟨(814885219/10000000000000 : ℚ),(40744261/500000000000 : ℚ)⟩, ⟨(9089332855343/10000000000000 : ℚ),(568083303459/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-962014109413/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (13424872328253/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2156188698288697/7813290000000000000 : ℚ), (207479600073731/888130000000000000 : ℚ), (-314681853361/195312500000 : ℚ)]
            pairSlope := ![(-73340304106121/7630166015625000 : ℚ), (-233167909084989/55508125000000000 : ℚ), (509994353361/195312500000 : ℚ)]
            pairLower := ![(-3449/44096 : ℚ), (-41/694 : ℚ), (123/128 : ℚ)]
            pairUpper := ![(67/2768 : ℚ), (91/2792 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7073633157/2500000000000 : ℚ),(28294532629/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(248608746819/10000000000000 : ℚ),(12430437341/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1284706167/1250000000000 : ℚ),(10277649337/10000000000000 : ℚ)⟩, ⟨(2408883779/5000000000000 : ℚ),(4817767559/10000000000000 : ℚ)⟩, ⟨(8980011293277/10000000000000 : ℚ),(4490005646639/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(54133181/1250000000000 : ℚ),(433065449/10000000000000 : ℚ)⟩, ⟨(30219701/312500000000 : ℚ),(967030433/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-355336537651/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (4906235507393/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(628428041770113/2604430000000000000 : ℚ), (44676457337059/222032500000000000 : ℚ), (-323618366037/195312500000 : ℚ)]
            pairSlope := ![(-345217618219253/40694218750000000 : ℚ), (-50975778129433/13877031250000000 : ℚ), (518930866037/195312500000 : ℚ)]
            pairLower := ![(-3449/44096 : ℚ), (-41/694 : ℚ), (123/128 : ℚ)]
            pairUpper := ![(67/2768 : ℚ), (91/2792 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25381181259/10000000000000 : ℚ),(1269059063/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(223010704881/10000000000000 : ℚ),(111505352441/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9048123001/10000000000000 : ℚ),(4524061501/5000000000000 : ℚ)⟩, ⟨(4182318107/10000000000000 : ℚ),(1045579527/2500000000000 : ℚ)⟩, ⟨(358485530717/400000000000 : ℚ),(4481069133963/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(179770727/5000000000000 : ℚ),(71908291/2000000000000 : ℚ)⟩, ⟨(814885219/10000000000000 : ℚ),(40744261/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-246119684419583/200000000000000 : ℚ), (-17/10 : ℚ), (-646072143709/200000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (440591604443703/200000000000000 : ℚ), (27/10 : ℚ), (10448331262191/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2323237226154193/15561415000000000000 : ℚ), (796182383053/3672250000000000 : ℚ), (-11486571555852059/7905000000000000 : ℚ)]
            pairSlope := ![(-952764531690847/60786777343750000 : ℚ), (-105039580876623/18361250000000000 : ℚ), (18890688409759/7719726562500 : ℚ)]
            pairLower := ![(-509/5536 : ℚ), (-11/174 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(1655/177664 : ℚ), (51/1864 : ℚ), (104807/108544 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1187632617/625000000000 : ℚ),(19002121873/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(4079551892997/5000000000000 : ℚ),(1631820757199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96743807983/5000000000000 : ℚ),(193487615967/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15904081493/10000000000000 : ℚ),(7952040747/5000000000000 : ℚ)⟩, ⟨(5784652563/10000000000000 : ℚ),(1446163141/2500000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8218189/2500000000000 : ℚ),(32872757/10000000000000 : ℚ)⟩, ⟨(12057729/200000000000 : ℚ),(602886451/10000000000000 : ℚ)⟩, ⟨(4548708097581/5000000000000 : ℚ),(9097416195163/10000000000000 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-100738786940859/80000000000000 : ℚ), (-7/4 : ℚ), (-236885010849/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (178429388489913/80000000000000 : ℚ), (11/4 : ℚ), (3790384789939/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(4114901324861951/31122830000000000000 : ℚ), (6879934878423/36722500000000000 : ℚ), (-1414828834450847/948600000000000 : ℚ)]
            pairSlope := ![(-422891501532217/30393388671875000 : ℚ), (-22982773518981/4590312500000000 : ℚ), (14388812820868/5789794921875 : ℚ)]
            pairLower := ![(-509/5536 : ℚ), (-11/174 : ℚ), (59/64 : ℚ)]
            pairUpper := ![(1655/177664 : ℚ), (51/1864 : ℚ), (104807/108544 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4230089479/2500000000000 : ℚ),(16920357917/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(8110426749541/10000000000000 : ℚ),(4055213374771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43072554431/2500000000000 : ℚ),(6891608709/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(705756167/500000000000 : ℚ),(14115123341/10000000000000 : ℚ)⟩, ⟨(5038711019/10000000000000 : ℚ),(251935551/500000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13009663/5000000000000 : ℚ),(26019327/10000000000000 : ℚ)⟩, ⟨(20144279/400000000000 : ℚ),(7868859/156250000000 : ℚ)⟩, ⟨(363259748821/400000000000 : ℚ),(4540746860263/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-919327040113/40000000000000 : ℚ), (-306578666856443/200000000000000 : ℚ), (-17/10 : ℚ), (-166456674719/40000000000000 : ℚ)]
            slope := ![(-35941111432047/200000000000000 : ℚ), (505941264884673/200000000000000 : ℚ), (27/10 : ℚ), (12254624939169/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(191431386150531/776134000000000000 : ℚ), (796182383053/3672250000000000 : ℚ), (-314681853361/195312500000 : ℚ)]
            pairSlope := ![(-327005691673423/30317734375000000 : ℚ), (-105039580876623/18361250000000000 : ℚ), (509994353361/195312500000 : ℚ)]
            pairLower := ![(-893/11072 : ℚ), (-11/174 : ℚ), (123/128 : ℚ)]
            pairUpper := ![(113/5552 : ℚ), (51/1864 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24478922751/10000000000000 : ℚ),(11952599/4882812500 : ℚ)⟩]
            anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(9369282683049/10000000000000 : ℚ),(187385653661/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226937498873/10000000000000 : ℚ),(113468749437/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5582883111/5000000000000 : ℚ),(11165766223/10000000000000 : ℚ)⟩, ⟨(5784652563/10000000000000 : ℚ),(1446163141/2500000000000 : ℚ)⟩, ⟨(8980011293277/10000000000000 : ℚ),(4490005646639/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(67801339/2500000000000 : ℚ),(271205357/10000000000000 : ℚ)⟩, ⟨(12057729/200000000000 : ℚ),(602886451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1747742012783/80000000000000 : ℚ), (-125996616742511/80000000000000 : ℚ), (-7/4 : ℚ), (-306594697399/80000000000000 : ℚ)]
            slope := ![(-13520993153701/80000000000000 : ℚ), (205729635571141/80000000000000 : ℚ), (11/4 : ℚ), (893312153239/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(839015715846339/3880670000000000000 : ℚ), (6879934878423/36722500000000000 : ℚ), (-323618366037/195312500000 : ℚ)]
            pairSlope := ![(-28880536565041/3031773437500000 : ℚ), (-22982773518981/4590312500000000 : ℚ), (518930866037/195312500000 : ℚ)]
            pairLower := ![(-893/11072 : ℚ), (-11/174 : ℚ), (123/128 : ℚ)]
            pairUpper := ![(113/5552 : ℚ), (51/1864 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21899621241/10000000000000 : ℚ),(10949810621/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1870269414283/2000000000000 : ℚ),(1168918383927/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50756372343/2500000000000 : ℚ),(203025489373/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2461273119/2500000000000 : ℚ),(9845092477/10000000000000 : ℚ)⟩, ⟨(5038711019/10000000000000 : ℚ),(251935551/500000000000 : ℚ)⟩, ⟨(358485530717/400000000000 : ℚ),(4481069133963/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13951141/625000000000 : ℚ),(223218257/10000000000000 : ℚ)⟩, ⟨(20144279/400000000000 : ℚ),(7868859/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 0 (61/64 : ℚ)
    (.split 0 (121/128 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-758716503063/40000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (31848308477901/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(18099271301509/214544250000000000 : ℚ), (-27305003622647/29650000000000000 : ℚ), (-1110695479559/722656250000 : ℚ)]
          pairSlope := ![(9582142307239/419031738281250 : ℚ), (65043139863273/1853125000000000 : ℚ), (1833351729559/722656250000 : ℚ)]
          pairLower := ![(-643/174848 : ℚ), (31/1104 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(19/172 : ℚ), (7/58 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111575956331/10000000000000 : ℚ),(27893989083/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(589783490331/10000000000000 : ℚ),(147445872583/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2672919/10000000000000 : ℚ),(66823/250000000000 : ℚ)⟩, ⟨(646636291/10000000000000 : ℚ),(161659073/2500000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(26104051399/10000000000000 : ℚ),(130520257/50000000000 : ℚ)⟩, ⟨(8287988391/2500000000000 : ℚ),(6630390713/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-1437283877369/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (11938759191711/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(72016407074193/953530000000000000 : ℚ), (-24723568480019/29650000000000000 : ℚ), (-1141267055761/722656250000 : ℚ)]
          pairSlope := ![(7629187861317/372472656250000 : ℚ), (3662453133411/115820312500000 : ℚ), (1863923305761/722656250000 : ℚ)]
          pairLower := ![(-643/174848 : ℚ), (31/1104 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(19/172 : ℚ), (7/58 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6416445881/625000000000 : ℚ),(102663134097/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10853417447/200000000000 : ℚ),(542670872351/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(201959/1000000000000 : ℚ),(2019591/10000000000000 : ℚ)⟩, ⟨(67606697/1250000000000 : ℚ),(540853577/10000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(584533199/250000000000 : ℚ),(23381327961/10000000000000 : ℚ)⟩, ⟨(3728229519/1250000000000 : ℚ),(29825836153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-280039869011107/200000000000000 : ℚ), (-17/10 : ℚ), (-3507391809787/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (477905209457301/200000000000000 : ℚ), (27/10 : ℚ), (30313625394717/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(60572953272939/487745000000000000 : ℚ), (-18963592640263/26002500000000000 : ℚ), (-1110695479559/722656250000 : ℚ)]
          pairSlope := ![(80712762676749/3810507812500000 : ℚ), (207493319152619/6500625000000000 : ℚ), (1833351729559/722656250000 : ℚ)]
          pairLower := ![(-73/12544 : ℚ), (67/2768 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(59/552 : ℚ), (19/164 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(8236466735619/10000000000000 : ℚ),(411823336781/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103158582639/10000000000000 : ℚ),(1289482283/125000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(8850096471431/10000000000000 : ℚ),(1106262058929/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112272686647/2000000000000 : ℚ),(140340858309/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2307461/2500000000000 : ℚ),(1845969/2000000000000 : ℚ)⟩, ⟨(54133181/1250000000000 : ℚ),(433065449/10000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(23881682573/10000000000000 : ℚ),(11940841287/5000000000000 : ℚ)⟩, ⟨(29686317831/10000000000000 : ℚ),(3710789729/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-114896984765441/80000000000000 : ℚ), (-7/4 : ℚ), (-1326925268799/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (194003842961731/80000000000000 : ℚ), (11/4 : ℚ), (11346968854221/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(108227998843331/975490000000000000 : ℚ), (-68489504468059/104010000000000000 : ℚ), (-1141267055761/722656250000 : ℚ)]
          pairSlope := ![(72178956598371/3810507812500000 : ℚ), (93250995966283/3250312500000000 : ℚ), (1863923305761/722656250000 : ℚ)]
          pairLower := ![(-73/12544 : ℚ), (67/2768 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(59/552 : ℚ), (19/164 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(2051731870811/2500000000000 : ℚ),(1641385496649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94780376341/10000000000000 : ℚ),(47390188171/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(440917824913/500000000000 : ℚ),(8818356498261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103154262311/2000000000000 : ℚ),(128942827889/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1427147/2000000000000 : ℚ),(891967/1250000000000 : ℚ)⟩, ⟨(179770727/5000000000000 : ℚ),(71908291/2000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10677770263/5000000000000 : ℚ),(21355540527/10000000000000 : ℚ)⟩, ⟨(6663337779/2500000000000 : ℚ),(26653351117/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (123/128 : ℚ)
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-3018661131341/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (27580679803503/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(4031457718079257/30789860000000000000 : ℚ), (-11198096946341/19966250000000000 : ℚ), (-5548760917863843/3770000000000000 : ℚ)]
            pairSlope := ![(1950267750866331/120272890625000000 : ℚ), (288399188868291/9983125000000000 : ℚ), (4540835429379/1840820312500 : ℚ)]
            pairLower := ![(-1401/176384 : ℚ), (113/5552 : ℚ), (475/512 : ℚ)]
            pairUpper := ![(4117/44288 : ℚ), (155/1396 : ℚ), (8927/9216 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2219603773/250000000000 : ℚ),(88784150921/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(255376664847/5000000000000 : ℚ),(102150665939/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(10688411/5000000000000 : ℚ),(21376823/10000000000000 : ℚ)⟩, ⟨(67801339/2500000000000 : ℚ),(271205357/10000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3276619049/2000000000000 : ℚ),(8191547623/5000000000000 : ℚ)⟩, ⟨(26467014523/10000000000000 : ℚ),(6616753631/2500000000000 : ℚ)⟩, ⟨(4587861405151/5000000000000 : ℚ),(9175722810303/10000000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-227771661087/16000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (10295325912179/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3573717341932969/30789860000000000000 : ℚ), (-10080983260117/19966250000000000 : ℚ), (-5696795359604647/3770000000000000 : ℚ)]
            pairSlope := ![(1732106700687779/120272890625000000 : ℚ), (258601999655743/9983125000000000 : ℚ), (1845072899649/736328125000 : ℚ)]
            pairLower := ![(-1401/176384 : ℚ), (113/5552 : ℚ), (475/512 : ℚ)]
            pairUpper := ![(4117/44288 : ℚ), (155/1396 : ℚ), (8927/9216 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16269404363/2000000000000 : ℚ),(10168377727/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116992339911/2500000000000 : ℚ),(93593871929/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8392901/5000000000000 : ℚ),(16785803/10000000000000 : ℚ)⟩, ⟨(13951141/625000000000 : ℚ),(223218257/10000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14548248009/10000000000000 : ℚ),(1454824801/1000000000000 : ℚ)⟩, ⟨(23712495947/10000000000000 : ℚ),(5928123987/2500000000000 : ℚ)⟩, ⟨(9161117194043/10000000000000 : ℚ),(2290279298511/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-3461245680319/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (30061894061277/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-162525432041/2838125000000000 : ℚ), (-11198096946341/19966250000000000 : ℚ), (-73068507212/45166015625 : ℚ)]
            pairSlope := ![(5279807394797/243901367187500 : ℚ), (288399188868291/9983125000000000 : ℚ), (118234522837/45166015625 : ℚ)]
            pairLower := ![(935/352768 : ℚ), (113/5552 : ℚ), (987/1024 : ℚ)]
            pairUpper := ![(143/1384 : ℚ), (155/1396 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101801343537/10000000000000 : ℚ),(50900671769/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(890722787/16000000000 : ℚ),(139175435469/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1104003/10000000000000 : ℚ),(276001/2500000000000 : ℚ)⟩, ⟨(67801339/2500000000000 : ℚ),(271205357/10000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(4358829219/2000000000000 : ℚ),(1362134131/625000000000 : ℚ)⟩, ⟨(26467014523/10000000000000 : ℚ),(6616753631/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1309146026367/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (11249981479451/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19041841862887/372362000000000000 : ℚ), (-10080983260117/19966250000000000 : ℚ), (-601193126179/361328125000 : ℚ)]
            pairSlope := ![(772993082459273/39999824218750000 : ℚ), (258601999655743/9983125000000000 : ℚ), (962521251179/361328125000 : ℚ)]
            pairLower := ![(935/352768 : ℚ), (113/5552 : ℚ), (987/1024 : ℚ)]
            pairUpper := ![(143/1384 : ℚ), (155/1396 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93510430453/10000000000000 : ℚ),(46755215227/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12784069863/250000000000 : ℚ),(511362794521/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(820609/10000000000000 : ℚ),(82061/1000000000000 : ℚ)⟩, ⟨(13951141/625000000000 : ℚ),(223218257/10000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2431979267/1250000000000 : ℚ),(19455834137/10000000000000 : ℚ)⟩, ⟨(23712495947/10000000000000 : ℚ),(5928123987/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2774246876607/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (26152723104291/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(587211429796357/3830035000000000000 : ℚ), (-12053480886799/29093000000000000 : ℚ), (-6488194383166739/4410000000000000 : ℚ)]
            pairSlope := ![(444564059558149/29922148437500000 : ℚ), (472934850710643/18183125000000000 : ℚ), (26551805974819/10766601562500 : ℚ)]
            pairLower := ![(-445/44288 : ℚ), (23/1392 : ℚ), (475/512 : ℚ)]
            pairUpper := ![(7963/88832 : ℚ), (99/932 : ℚ), (52555/54272 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81595496369/10000000000000 : ℚ),(8159549637/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(121077421779/2500000000000 : ℚ),(484309687117/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(20163673/5000000000000 : ℚ),(40327347/10000000000000 : ℚ)⟩, ⟨(19308531/1250000000000 : ℚ),(154468249/10000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1856434613/1250000000000 : ℚ),(2970295381/2000000000000 : ℚ)⟩, ⟨(23485080981/10000000000000 : ℚ),(11742540491/5000000000000 : ℚ)⟩, ⟨(4584301606443/5000000000000 : ℚ),(9168603212887/10000000000000 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-1045012237021/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (9747045386089/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(415378365349239/3064028000000000000 : ℚ), (-108174184800363/290930000000000000 : ℚ), (-6661242749814631/4410000000000000 : ℚ)]
            pairSlope := ![(788337624619043/59844296875000000 : ℚ), (84605317634493/3636625000000000 : ℚ), (53943434589337/21533203125000 : ℚ)]
            pairLower := ![(-445/44288 : ℚ), (23/1392 : ℚ), (475/512 : ℚ)]
            pairUpper := ![(7963/88832 : ℚ), (99/932 : ℚ), (52555/54272 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37321865607/5000000000000 : ℚ),(14928746243/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(443047517549/10000000000000 : ℚ),(8860950351/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(32040799/10000000000000 : ℚ),(40051/12500000000 : ℚ)⟩, ⟨(125818253/10000000000000 : ℚ),(62909127/5000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3291054063/2500000000000 : ℚ),(13164216253/10000000000000 : ℚ)⟩, ⟨(5248594667/2500000000000 : ℚ),(20994378669/10000000000000 : ℚ)⟩, ⟨(9153877346867/10000000000000 : ℚ),(2288469336717/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-864087445719/200000000000000 : ℚ), (-309105016239931/200000000000000 : ℚ), (-17/10 : ℚ), (-3188181900219/200000000000000 : ℚ)]
            slope := ![(-12547421060067/200000000000000 : ℚ), (101712463792443/40000000000000 : ℚ), (27/10 : ℚ), (28546001042733/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-48178640849409/6109598000000000000 : ℚ), (-12053480886799/29093000000000000 : ℚ), (-73068507212/45166015625 : ℚ)]
            pairSlope := ![(595399232060123/29832021484375000 : ℚ), (472934850710643/18183125000000000 : ℚ), (118234522837/45166015625 : ℚ)]
            pairLower := ![(35/88576 : ℚ), (23/1392 : ℚ), (987/1024 : ℚ)]
            pairUpper := ![(277/2776 : ℚ), (99/932 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93770055887/10000000000000 : ℚ),(5860628493/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(4708910360761/5000000000000 : ℚ),(9417820721523/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(528629648939/10000000000000 : ℚ),(26431482447/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3237/5000000000000 : ℚ),(259/400000000000 : ℚ)⟩, ⟨(19308531/1250000000000 : ℚ),(154468249/10000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(991819937/500000000000 : ℚ),(19836398741/10000000000000 : ℚ)⟩, ⟨(23485080981/10000000000000 : ℚ),(11742540491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-63706348487/16000000000000 : ℚ), (-127054194577237/80000000000000 : ℚ), (-7/4 : ℚ), (-1204031484121/80000000000000 : ℚ)]
            slope := ![(-4576456054269/80000000000000 : ℚ), (41365371709453/16000000000000 : ℚ), (11/4 : ℚ), (10666448263163/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-107338672194863/15273995000000000000 : ℚ), (-108174184800363/290930000000000000 : ℚ), (-601193126179/361328125000 : ℚ)]
            pairSlope := ![(106118552025417/5966404296875000 : ℚ), (84605317634493/3636625000000000 : ℚ), (962521251179/361328125000 : ℚ)]
            pairLower := ![(35/88576 : ℚ), (23/1392 : ℚ), (987/1024 : ℚ)]
            pairUpper := ![(277/2776 : ℚ), (99/932 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2687570277/312500000000 : ℚ),(17200449773/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(9401220843057/10000000000000 : ℚ),(4700610421529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60604819677/1250000000000 : ℚ),(484838557417/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7/16000000000 : ℚ),(547/1250000000000 : ℚ)⟩, ⟨(125818253/10000000000000 : ℚ),(62909127/5000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3535459289/2000000000000 : ℚ),(8838648223/5000000000000 : ℚ)⟩, ⟨(5248594667/2500000000000 : ℚ),(20994378669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![15/16,0,-1/4,3/4] : Fin 4 → ℝ) i) ((![31/32,1/2,-1/16,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![15/16,0,-1/4,3/4] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![31/32,1/2,-1/16,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![15/16,0,-1/4,3/4] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![31/32,1/2,-1/16,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart046
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![15/16,0,-1/4,3/4] : Fin 4 → ℝ) i) ((![31/32,1/2,-1/16,1] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfFarEta12CoverPart046.checkedPacket

#print axioms solution
