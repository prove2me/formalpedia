-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_011_region_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:16:25.015117+00:00
-- url     : https://prove2.me/submissions/d7564be5-1717-452b-a6fa-ff50ac0e446a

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
namespace HlawkaHalfFarEta12CoverPart015
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (-5/8 : ℚ)) 0 (7/8 : ℚ)) 3 (1/2 : ℚ)) 0 (15/16 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-7/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-7/16 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 0 (31/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-4135873777321/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-6725717910207/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1438312708857287/13630000000000000 : ℚ), (-832568297863403/16810000000000000 : ℚ), (-41259404066919/69500000000000 : ℚ)]
          pairSlope := ![(-224174149221253/425937500000000 : ℚ), (-43788068837051/131328125000000 : ℚ), (7896145880119/5429687500000 : ℚ)]
          pairLower := ![(-22/43 : ℚ), (-137/344 : ℚ), (15/28 : ℚ)]
          pairUpper := ![(-85/352 : ℚ), (-31/176 : ℚ), (379/448 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12164334639/1000000000000 : ℚ),(121643346391/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38921978647/625000000000 : ℚ),(622751658353/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(818740761409/5000000000000 : ℚ),(1637481522819/10000000000000 : ℚ)⟩, ⟨(41630127473/500000000000 : ℚ),(832602549461/10000000000000 : ℚ)⟩, ⟨(1854042626459/10000000000000 : ℚ),(92702131323/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(43131633247/2000000000000 : ℚ),(53914541559/2500000000000 : ℚ)⟩, ⟨(23000240591/2500000000000 : ℚ),(18400192473/2000000000000 : ℚ)⟩, ⟨(6366125986527/10000000000000 : ℚ),(198941437079/312500000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-1569477405927/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-12626304155377/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4232255062038853/40890000000000000 : ℚ), (-805696345025797/16810000000000000 : ℚ), (-166810893326417/278000000000000 : ℚ)]
          pairSlope := ![(-653995599272741/1277812500000000 : ℚ), (-336205635234117/1050625000000000 : ℚ), (7903058271507/5429687500000 : ℚ)]
          pairLower := ![(-22/43 : ℚ), (-137/344 : ℚ), (15/28 : ℚ)]
          pairUpper := ![(-85/352 : ℚ), (-31/176 : ℚ), (379/448 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112105528993/10000000000000 : ℚ),(56052764497/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(573922916153/10000000000000 : ℚ),(286961458077/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(791761032777/5000000000000 : ℚ),(316704413111/2000000000000 : ℚ)⟩, ⟨(99393012911/1250000000000 : ℚ),(795144103289/10000000000000 : ℚ)⟩, ⟨(56158616207/312500000000 : ℚ),(14376605749/80000000000 : ℚ)⟩]
          upperPowers := ![⟨(200867521637/10000000000000 : ℚ),(100433760819/5000000000000 : ℚ)⟩, ⟨(84349948459/10000000000000 : ℚ),(4217497423/500000000000 : ℚ)⟩, ⟨(1578277254157/2500000000000 : ℚ),(6313109016629/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-1803944826241/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (-3988920426687/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-254585138215871/4220000000000000 : ℚ), (-832568297863403/16810000000000000 : ℚ), (-19445175871187/16250000000000 : ℚ)]
          pairSlope := ![(-104113064118481/263750000000000 : ℚ), (-43788068837051/131328125000000 : ℚ), (35695175871187/16250000000000 : ℚ)]
          pairLower := ![(-313/688 : ℚ), (-137/344 : ℚ), (43/56 : ℚ)]
          pairUpper := ![(-31/176 : ℚ), (-31/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5305720077/1000000000000 : ℚ),(53057200771/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23084030247/625000000000 : ℚ),(369344483953/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1192561893849/10000000000000 : ℚ),(23851237877/200000000000 : ℚ)⟩, ⟨(41630127473/500000000000 : ℚ),(832602549461/10000000000000 : ℚ)⟩, ⟨(2450344580629/5000000000000 : ℚ),(4900689161259/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(23000240591/2500000000000 : ℚ),(18400192473/2000000000000 : ℚ)⟩, ⟨(23000240591/2500000000000 : ℚ),(18400192473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-674121230633/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (-7374285269109/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-309471010079661/5275000000000000 : ℚ), (-805696345025797/16810000000000000 : ℚ), (-19895280597629/16250000000000 : ℚ)]
          pairSlope := ![(-125600699574691/329687500000000 : ℚ), (-336205635234117/1050625000000000 : ℚ), (36145280597629/16250000000000 : ℚ)]
          pairLower := ![(-313/688 : ℚ), (-137/344 : ℚ), (43/56 : ℚ)]
          pairUpper := ![(-31/176 : ℚ), (-31/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6018939559/1250000000000 : ℚ),(48151516473/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(335194784959/10000000000000 : ℚ),(1047483703/31250000000 : ℚ)⟩]
          lowerPowers := ![⟨(1146512312727/10000000000000 : ℚ),(143314039091/1250000000000 : ℚ)⟩, ⟨(99393012911/1250000000000 : ℚ),(795144103289/10000000000000 : ℚ)⟩, ⟨(1209097121513/2500000000000 : ℚ),(4836388486053/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(84349948459/10000000000000 : ℚ),(4217497423/500000000000 : ℚ)⟩, ⟨(84349948459/10000000000000 : ℚ),(4217497423/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-1143390829243/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-41231863371087/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-837843200489477/6990000000000000 : ℚ), (-42675579472037/685000000000000 : ℚ), (-350037311484119/565000000000000 : ℚ)]
          pairSlope := ![(-15178733804069/27304687500000 : ℚ), (-492498880401/1337890625000 : ℚ), (13042789962917/8828125000000 : ℚ)]
          pairLower := ![(-181/352 : ℚ), (-71/176 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(-749/2816 : ℚ), (-147/704 : ℚ), (347/416 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(168145710181/10000000000000 : ℚ),(84072855091/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76355302539/1000000000000 : ℚ),(763553025391/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(207480350873/1250000000000 : ℚ),(331968561397/2000000000000 : ℚ)⟩, ⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(55991583141/2000000000000 : ℚ),(139978957853/5000000000000 : ℚ)⟩, ⟨(145650045333/10000000000000 : ℚ),(72825022667/5000000000000 : ℚ)⟩, ⟨(6128265738557/10000000000000 : ℚ),(3064132869279/5000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-2182509571547/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-622965798257/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-274383700619761/2330000000000000 : ℚ), (-20711010204673/342500000000000 : ℚ), (-353971519037119/565000000000000 : ℚ)]
          pairSlope := ![(-2463136951759/4550781250000 : ℚ), (-15159792593/42812500000 : ℚ), (13057937101417/8828125000000 : ℚ)]
          pairLower := ![(-181/352 : ℚ), (-71/176 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(-749/2816 : ℚ), (-147/704 : ℚ), (347/416 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(155893540823/10000000000000 : ℚ),(19486692603/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(707915679837/10000000000000 : ℚ),(353957839919/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(160554970951/1000000000000 : ℚ),(1605549709511/10000000000000 : ℚ)⟩, ⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(32752557887/1250000000000 : ℚ),(262020463097/10000000000000 : ℚ)⟩, ⟨(134678371983/10000000000000 : ℚ),(8417398249/625000000000 : ℚ)⟩, ⟨(6072945678557/10000000000000 : ℚ),(3036472839279/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-2950392194231/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (-27186283414467/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-132311884302931/1760000000000000 : ℚ), (-42675579472037/685000000000000 : ℚ), (-2677587092977/2187500000000 : ℚ)]
          pairSlope := ![(-214892914669/500000000000 : ℚ), (-492498880401/1337890625000 : ℚ), (4865087092977/2187500000000 : ℚ)]
          pairLower := ![(-323/704 : ℚ), (-71/176 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(-147/704 : ℚ), (-147/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17355248201/2000000000000 : ℚ),(43388120503/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25172484643/500000000000 : ℚ),(503449692861/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(610057309339/5000000000000 : ℚ),(1220114618679/10000000000000 : ℚ)⟩, ⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(145650045333/10000000000000 : ℚ),(72825022667/5000000000000 : ℚ)⟩, ⟨(145650045333/10000000000000 : ℚ),(72825022667/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-1112630873519/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (-10143807494183/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-129003000494107/1760000000000000 : ℚ), (-20711010204673/342500000000000 : ℚ), (-1370288898017/1093750000000 : ℚ)]
          pairSlope := ![(-1038819006553/2500000000000 : ℚ), (-15159792593/42812500000 : ℚ), (2464038898017/1093750000000 : ℚ)]
          pairLower := ![(-323/704 : ℚ), (-71/176 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(-147/704 : ℚ), (-147/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79473633821/10000000000000 : ℚ),(39736816911/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(230541079413/5000000000000 : ℚ),(461082158827/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(146687172317/1250000000000 : ℚ),(1173497378537/10000000000000 : ℚ)⟩, ⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(134678371983/10000000000000 : ℚ),(8417398249/625000000000 : ℚ)⟩, ⟨(134678371983/10000000000000 : ℚ),(8417398249/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (31/32 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (31/32 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (3/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 1 (1/2 : ℚ)
    (.cell
      { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-79428741769/200000000000000 : ℚ)]
        slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (-2791855797201/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-31286950291939/1650000000000000 : ℚ), (-1845933696561/956875000000000 : ℚ), (-7806984579163/10100000000000 : ℚ)]
        pairSlope := ![(-11023311507983/51562500000000 : ℚ), (-165518372991147/1913750000000000 : ℚ), (26443748272053/15781250000000 : ℚ)]
        pairLower := ![(-29/86 : ℚ), (-155/696 : ℚ), (41/64 : ℚ)]
        pairUpper := ![(-67/688 : ℚ), (-1/44 : ℚ), (97/112 : ℚ)]
        anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1168069731/5000000000000 : ℚ),(2336139463/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51701033281/10000000000000 : ℚ),(25850516641/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(66410811789/1250000000000 : ℚ),(531286494313/10000000000000 : ℚ)⟩, ⟨(43330195327/2500000000000 : ℚ),(173320781309/10000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(371486623/200000000000 : ℚ),(18574331151/10000000000000 : ℚ)⟩, ⟨(365323637/10000000000000 : ℚ),(182661819/5000000000000 : ℚ)⟩, ⟨(6782581505151/10000000000000 : ℚ),(52988918009/78125000000 : ℚ)⟩] }
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-28014106719/80000000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (-974253289493/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-2489796565183/137500000000000 : ℚ), (-13730262054879/7655000000000000 : ℚ), (-396213177514201/505000000000000 : ℚ)]
        pairSlope := ![(-6975287747203/34375000000000 : ℚ), (-153578792452107/1913750000000000 : ℚ), (26566799081487/15781250000000 : ℚ)]
        pairLower := ![(-29/86 : ℚ), (-155/696 : ℚ), (41/64 : ℚ)]
        pairUpper := ![(-67/688 : ℚ), (-1/44 : ℚ), (97/112 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2001007621/10000000000000 : ℚ),(1000503811/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44284240431/10000000000000 : ℚ),(2767765027/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(503180443187/10000000000000 : ℚ),(125795110797/2500000000000 : ℚ)⟩, ⟨(80390876793/5000000000000 : ℚ),(160781753587/10000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2066557603/1250000000000 : ℚ),(661298433/400000000000 : ℚ)⟩, ⟨(60469327/2000000000000 : ℚ),(75586659/2500000000000 : ℚ)⟩, ⟨(1346798743541/2000000000000 : ℚ),(3366996858853/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-120600556793/200000000000000 : ℚ)]
        slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (-3631532497713/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-1113127149922693/76730000000000000 : ℚ), (-6143203295299/1310000000000000 : ℚ), (-127033803093967/190000000000000 : ℚ)]
        pairSlope := ![(-93944712027573/479562500000000 : ℚ), (-869956676789/8187500000000 : ℚ), (13729468532381/8906250000000 : ℚ)]
        pairLower := ![(-919/2784 : ℚ), (-163/688 : ℚ), (33/56 : ℚ)]
        pairUpper := ![(-7/88 : ℚ), (-2/43 : ℚ), (27/32 : ℚ)]
        anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1773537599/5000000000000 : ℚ),(3547075199/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67250601809/10000000000000 : ℚ),(6725060181/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(501585481443/10000000000000 : ℚ),(125396370361/2500000000000 : ℚ)⟩, ⟨(10242070313/500000000000 : ℚ),(204841406261/10000000000000 : ℚ)⟩, ⟨(1199084996961/5000000000000 : ℚ),(2398169993923/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5378132499/5000000000000 : ℚ),(10756264999/10000000000000 : ℚ)⟩, ⟨(252590003/1000000000000 : ℚ),(2525900031/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
      { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-8573085169/16000000000000 : ℚ)]
        slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (-1277107828117/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-265045890664343/19182500000000000 : ℚ), (-2873190023779/655000000000000 : ℚ), (-6769677029323/10000000000000 : ℚ)]
        pairSlope := ![(-111267373223061/599453125000000 : ℚ), (-2025775276033/20468750000000 : ℚ), (362141228141/234375000000 : ℚ)]
        pairLower := ![(-919/2784 : ℚ), (-163/688 : ℚ), (33/56 : ℚ)]
        pairUpper := ![(-7/88 : ℚ), (-2/43 : ℚ), (27/32 : ℚ)]
        anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(306181613/1000000000000 : ℚ),(3061816131/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58050355823/10000000000000 : ℚ),(3628147239/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(474544857271/10000000000000 : ℚ),(59318107159/1250000000000 : ℚ)⟩, ⟨(190610889033/10000000000000 : ℚ),(95305444517/5000000000000 : ℚ)⟩, ⟨(583897033841/2500000000000 : ℚ),(467117627073/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(9477466579/10000000000000 : ℚ),(473873329/500000000000 : ℚ)⟩, ⟨(2166677309/10000000000000 : ℚ),(216667731/1000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (1/2 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 1 (1/2 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 0 (61/64 : ℚ)
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-203034113846609/200000000000000 : ℚ), (-17/10 : ℚ), (-27688164547/200000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (390313390323339/200000000000000 : ℚ), (27/10 : ℚ), (-1437877473507/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21684105131427/1090000000000000 : ℚ), (-677291316291/69250000000000 : ℚ), (-2345194841993/1796875000000 : ℚ)]
          pairSlope := ![(-5131356933143/27250000000000 : ℚ), (-25562547130747/216406250000000 : ℚ), (4142069841993/1796875000000 : ℚ)]
          pairLower := ![(-97/340 : ℚ), (-295/1384 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-1/8 : ℚ), (-35/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(2985795791861/5000000000000 : ℚ),(5971591583723/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(814357779/10000000000000 : ℚ),(40717889/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(903503218341/1250000000000 : ℚ),(7228025746729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1331368031/500000000000 : ℚ),(26627360621/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(33829112671/1000000000000 : ℚ),(338291126711/10000000000000 : ℚ)⟩, ⟨(153975633583/10000000000000 : ℚ),(9623477099/625000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(19648008093/10000000000000 : ℚ),(9824004047/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-82807877530921/80000000000000 : ℚ), (-7/4 : ℚ), (-1915347761/16000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (157505561044931/80000000000000 : ℚ), (11/4 : ℚ), (-492068038869/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-20634446826061/1090000000000000 : ℚ), (-12714948595769/1385000000000000 : ℚ), (-150182656463/112304687500 : ℚ)]
          pairSlope := ![(-484296521883/2725000000000 : ℚ), (-47581516874881/432812500000000 : ℚ), (262487343963/112304687500 : ℚ)]
          pairLower := ![(-97/340 : ℚ), (-295/1384 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-1/8 : ℚ), (-35/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(739356049383/1250000000000 : ℚ),(1182969679013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68405277/1000000000000 : ℚ),(684052771/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(357967184193/500000000000 : ℚ),(7159343683861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22366729039/10000000000000 : ℚ),(279584113/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(31772782321/1000000000000 : ℚ),(317727823211/10000000000000 : ℚ)⟩, ⟨(142523440001/10000000000000 : ℚ),(71261720001/5000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(8753158683/5000000000000 : ℚ),(17506317367/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-22795079537/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (1272177569169/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3591947001359/591757812500000 : ℚ), (-14478853255639/16945000000000000 : ℚ), (-547100916415213/452500000000000 : ℚ)]
            pairSlope := ![(-45336673119577/473406250000000 : ℚ), (-16607683576253/423625000000000 : ℚ), (15446403764561/7070312500000 : ℚ)]
            pairLower := ![(-137/680 : ℚ), (-371/2768 : ℚ), (213/256 : ℚ)]
            pairUpper := ![(-99/1376 : ℚ), (-1/44 : ℚ), (209/224 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(335221757/5000000000000 : ℚ),(134088703/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23558843873/10000000000000 : ℚ),(11779421937/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(132242626727/10000000000000 : ℚ),(16530328341/1250000000000 : ℚ)⟩, ⟨(11000213973/2500000000000 : ℚ),(44000855893/10000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8202481393/10000000000000 : ℚ),(4101240697/5000000000000 : ℚ)⟩, ⟨(365323637/10000000000000 : ℚ),(182661819/5000000000000 : ℚ)⟩, ⟨(8293260800883/10000000000000 : ℚ),(2073315200221/2500000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-7855984931/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (433797521069/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-857704060303797/151490000000000000 : ℚ), (-3287977491467/4236250000000000 : ℚ), (-1119382369187239/905000000000000 : ℚ)]
            pairSlope := ![(-1049636760331/11835156250000 : ℚ), (-15030659974627/423625000000000 : ℚ), (3127100805059/1414062500000 : ℚ)]
            pairLower := ![(-137/680 : ℚ), (-371/2768 : ℚ), (213/256 : ℚ)]
            pairUpper := ![(-99/1376 : ℚ), (-1/44 : ℚ), (209/224 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(561141779/10000000000000 : ℚ),(28057089/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19718069139/10000000000000 : ℚ),(985903457/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(61031220363/5000000000000 : ℚ),(122062440727/10000000000000 : ℚ)⟩, ⟨(1989717959/500000000000 : ℚ),(39794359181/10000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3595556323/5000000000000 : ℚ),(7191112647/10000000000000 : ℚ)⟩, ⟨(60469327/2000000000000 : ℚ),(75586659/2500000000000 : ℚ)⟩, ⟨(8264569504081/10000000000000 : ℚ),(4132284752041/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-100664185213/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (648201702069/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-83728028755559/27910000000000000 : ℚ), (-14478853255639/16945000000000000 : ℚ), (-253810400809/167968750000 : ℚ)]
            pairSlope := ![(-6099134495171/87218750000000 : ℚ), (-16607683576253/423625000000000 : ℚ), (421779150809/167968750000 : ℚ)]
            pairLower := ![(-967/5440 : ℚ), (-371/2768 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-2/43 : ℚ), (-1/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(92522229/312500000000 : ℚ),(2960711329/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60018676117/10000000000000 : ℚ),(30009338059/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(94304941681/10000000000000 : ℚ),(47152470841/5000000000000 : ℚ)⟩, ⟨(11000213973/2500000000000 : ℚ),(44000855893/10000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(252590003/1000000000000 : ℚ),(2525900031/10000000000000 : ℚ)⟩, ⟨(365323637/10000000000000 : ℚ),(182661819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-35659855921/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (227192803563/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17020969177621/6140200000000000 : ℚ), (-3287977491467/4236250000000000 : ℚ), (-260717465373/167968750000 : ℚ)]
            pairSlope := ![(-61649074399907/959406250000000 : ℚ), (-15030659974627/423625000000000 : ℚ), (428686215373/167968750000 : ℚ)]
            pairLower := ![(-967/5440 : ℚ), (-371/2768 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-2/43 : ℚ), (-1/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(636783141/2500000000000 : ℚ),(509426513/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25817364041/5000000000000 : ℚ),(51634728083/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(43250968203/5000000000000 : ℚ),(86501936407/10000000000000 : ℚ)⟩, ⟨(1989717959/500000000000 : ℚ),(39794359181/10000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2166677309/10000000000000 : ℚ),(216667731/1000000000000 : ℚ)⟩, ⟨(60469327/2000000000000 : ℚ),(75586659/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-203034113846609/200000000000000 : ℚ), (-17/10 : ℚ), (-74177236783/200000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (390313390323339/200000000000000 : ℚ), (27/10 : ℚ), (-2674167184539/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7968459748730683/364290000000000000 : ℚ), (-3293918156195889/264590000000000000 : ℚ), (-2345194841993/1796875000000 : ℚ)]
          pairSlope := ![(-223159902770057/1138406250000000 : ℚ), (-138214456788309/1033554687500000 : ℚ), (4142069841993/1796875000000 : ℚ)]
          pairLower := ![(-395/1376 : ℚ), (-155/696 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-371/2768 : ℚ), (-323/2816 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(2985795791861/5000000000000 : ℚ),(5971591583723/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2181683433/10000000000000 : ℚ),(1090841717/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(903503218341/1250000000000 : ℚ),(7228025746729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(773775227/156250000000 : ℚ),(49521614529/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(171993641261/5000000000000 : ℚ),(343987282523/10000000000000 : ℚ)⟩, ⟨(43330195327/2500000000000 : ℚ),(173320781309/10000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(11000213973/2500000000000 : ℚ),(44000855893/10000000000000 : ℚ)⟩, ⟨(28896061571/10000000000000 : ℚ),(7224015393/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-82807877530921/80000000000000 : ℚ), (-7/4 : ℚ), (-26128809151/80000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (157505561044931/80000000000000 : ℚ), (11/4 : ℚ), (-932003027417/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7591958592780251/364290000000000000 : ℚ), (-3103339595841887/264590000000000000 : ℚ), (-150182656463/112304687500 : ℚ)]
          pairSlope := ![(-42161766131687/227681250000000 : ℚ), (-64526146090527/516777343750000 : ℚ), (262487343963/112304687500 : ℚ)]
          pairLower := ![(-395/1376 : ℚ), (-155/696 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(-371/2768 : ℚ), (-323/2816 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(739356049383/1250000000000 : ℚ),(1182969679013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1866343509/10000000000000 : ℚ),(186634351/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(357967184193/500000000000 : ℚ),(7159343683861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42363773973/10000000000000 : ℚ),(21181886987/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(32317765083/1000000000000 : ℚ),(323177650831/10000000000000 : ℚ)⟩, ⟨(80390876793/5000000000000 : ℚ),(160781753587/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1989717959/500000000000 : ℚ),(39794359181/10000000000000 : ℚ)⟩, ⟨(6482718391/2500000000000 : ℚ),(5186174713/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-4894634757/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (482924307987/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-493292856941/71406250000000 : ℚ), (-53296988987501/32470000000000000 : ℚ), (-170912404810319/141875000000000 : ℚ)]
            pairSlope := ![(-7181148288121/71406250000000 : ℚ), (-12205156873107/253671875000000 : ℚ), (19325182492827/8867187500000 : ℚ)]
            pairLower := ![(-13/64 : ℚ), (-199/1392 : ℚ), (213/256 : ℚ)]
            pairUpper := ![(-439/5536 : ℚ), (-13/352 : ℚ), (67/72 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35989961/2500000000000 : ℚ),(28791969/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(447152137/500000000000 : ℚ),(8943042741/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(13092343153/2500000000000 : ℚ),(52369372613/10000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(426662797/400000000000 : ℚ),(5333284963/5000000000000 : ℚ)⟩, ⟨(169391601/1250000000000 : ℚ),(1355132809/10000000000000 : ℚ)⟩, ⟨(8233874190863/10000000000000 : ℚ),(514617136929/625000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-1639484109/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (160046355953/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-88474588586021/13710000000000000 : ℚ), (-48709680856539/32470000000000000 : ℚ), (-349666339055777/283750000000000 : ℚ)]
            pairSlope := ![(-19971420547883/214218750000000 : ℚ), (-22186474372557/507343750000000 : ℚ), (3912066601659/1773437500000 : ℚ)]
            pairLower := ![(-13/64 : ℚ), (-199/1392 : ℚ), (213/256 : ℚ)]
            pairUpper := ![(-439/5536 : ℚ), (-13/352 : ℚ), (67/72 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58553003/5000000000000 : ℚ),(117106007/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7274834361/10000000000000 : ℚ),(3637417181/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(4751580191/1000000000000 : ℚ),(47515801911/10000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4698488963/5000000000000 : ℚ),(9396977927/10000000000000 : ℚ)⟩, ⟨(287271077/2500000000000 : ℚ),(1149084309/10000000000000 : ℚ)⟩, ⟨(8204296406151/10000000000000 : ℚ),(1025537050769/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-44845095287/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (389591440227/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-102331572696457/27630000000000000 : ℚ), (-53296988987501/32470000000000000 : ℚ), (-253810400809/167968750000 : ℚ)]
            pairSlope := ![(-16113300256949/215859375000000 : ℚ), (-12205156873107/253671875000000 : ℚ), (421779150809/167968750000 : ℚ)]
            pairLower := ![(-23/128 : ℚ), (-199/1392 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-19/346 : ℚ), (-13/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1318973389/10000000000000 : ℚ),(131897339/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18036640751/5000000000000 : ℚ),(36073281503/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(13092343153/2500000000000 : ℚ),(52369372613/10000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(988710769/2500000000000 : ℚ),(3954843077/10000000000000 : ℚ)⟩, ⟨(169391601/1250000000000 : ℚ),(1355132809/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-626003239/3200000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (672606176099/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1480410566437/431718750000000 : ℚ), (-48709680856539/32470000000000000 : ℚ), (-260717465373/167968750000 : ℚ)]
            pairSlope := ![(-463255293499/6745605468750 : ℚ), (-22186474372557/507343750000000 : ℚ), (428686215373/167968750000 : ℚ)]
            pairLower := ![(-23/128 : ℚ), (-199/1392 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-19/346 : ℚ), (-13/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44714517/400000000000 : ℚ),(558931463/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7643252001/2500000000000 : ℚ),(6114601601/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(4751580191/1000000000000 : ℚ),(47515801911/10000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(27365483/80000000000 : ℚ),(53448209/156250000000 : ℚ)⟩, ⟨(287271077/2500000000000 : ℚ),(1149084309/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 0 (61/64 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1779707009/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (-255409808067/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1694851548375099/265630000000000000 : ℚ), (-507663581570133/109970000000000000 : ℚ), (-637700916156059/570000000000000 : ℚ)]
          pairSlope := ![(-272176259865103/2075234375000000 : ℚ), (-143899743006717/1374625000000000 : ℚ), (18564481983943/8906250000000 : ℚ)]
          pairLower := ![(-2981/11072 : ℚ), (-319/1360 : ℚ), (89/112 : ℚ)]
          pairUpper := ![(-9/176 : ℚ), (-2/43 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26172161/5000000000000 : ℚ),(52344323/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(236490563/500000000000 : ℚ),(4729811261/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3616403993/125000000000 : ℚ),(289312319441/10000000000000 : ℚ)⟩, ⟨(199379173637/10000000000000 : ℚ),(99689586819/5000000000000 : ℚ)⟩, ⟨(336003943169/625000000000 : ℚ),(1075212618141/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1631325319/5000000000000 : ℚ),(3262650639/10000000000000 : ℚ)⟩, ⟨(252590003/1000000000000 : ℚ),(2525900031/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-117011599/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (-83074508451/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1595210093997511/265630000000000000 : ℚ), (-9493273350381/2199400000000000 : ℚ), (-5089628403853/4453125000000 : ℚ)]
          pairSlope := ![(-255124196366567/2075234375000000 : ℚ), (-133969353559851/1374625000000000 : ℚ), (9383207914661/4453125000000 : ℚ)]
          pairLower := ![(-2981/11072 : ℚ), (-319/1360 : ℚ), (89/112 : ℚ)]
          pairUpper := ![(-9/176 : ℚ), (-2/43 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8357971/2000000000000 : ℚ),(1305933/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188805701/500000000000 : ℚ),(3776114021/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(67735092887/2500000000000 : ℚ),(270940371549/10000000000000 : ℚ)⟩, ⟨(18543528683/1000000000000 : ℚ),(185435286831/10000000000000 : ℚ)⟩, ⟨(1062925807211/2000000000000 : ℚ),(664328629507/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(281194657/1000000000000 : ℚ),(2811946571/10000000000000 : ℚ)⟩, ⟨(2166677309/10000000000000 : ℚ),(216667731/1000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-9923760873/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (-753611749587/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-289455259670709/24665000000000000 : ℚ), (-5566998431363/372500000000000 : ℚ), (-1056593464769/718750000000 : ℚ)]
            pairSlope := ![(-5807949668719/42152099609375 : ℚ), (-1384926865451/9312500000000 : ℚ), (1775343464769/718750000000 : ℚ)]
            pairLower := ![(-5341/22144 : ℚ), (-319/1360 : ℚ), (201/224 : ℚ)]
            pairUpper := ![(-35/352 : ℚ), (-1/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145937659/5000000000000 : ℚ),(291875319/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(697788657/500000000000 : ℚ),(13955773141/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(42995159033/2000000000000 : ℚ),(107487897583/5000000000000 : ℚ)⟩, ⟨(199379173637/10000000000000 : ℚ),(99689586819/5000000000000 : ℚ)⟩, ⟨(7463795050329/10000000000000 : ℚ),(746379505033/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(19648008093/10000000000000 : ℚ),(9824004047/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-3367810009/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (-253045579831/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-545831367826809/49330000000000000 : ℚ), (-21045641086771/1490000000000000 : ℚ), (-5424096043801/3593750000000 : ℚ)]
            pairSlope := ![(-347704517269021/2697734375000000 : ℚ), (-259399210037/1862500000000 : ℚ), (9017846043801/3593750000000 : ℚ)]
            pairLower := ![(-5341/22144 : ℚ), (-319/1360 : ℚ), (201/224 : ℚ)]
            pairUpper := ![(-35/352 : ℚ), (-1/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7517433/312500000000 : ℚ),(240557857/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1150207181/1000000000000 : ℚ),(11502071811/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(200220199273/10000000000000 : ℚ),(100110099637/5000000000000 : ℚ)⟩, ⟨(18543528683/1000000000000 : ℚ),(185435286831/10000000000000 : ℚ)⟩, ⟨(7423472558913/10000000000000 : ℚ),(3711736279457/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8753158683/5000000000000 : ℚ),(17506317367/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-93038624039/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (616835648439/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-380311601557151/334975000000000000 : ℚ), (-303021304161313/125770000000000000 : ℚ), (-997526596387/671875000000 : ℚ)]
            pairSlope := ![(-134938729104113/2616992187500000 : ℚ), (-35146363771/614111328125 : ℚ), (1669401596387/671875000000 : ℚ)]
            pairLower := ![(-7097/44288 : ℚ), (-419/2720 : ℚ), (405/448 : ℚ)]
            pairUpper := ![(-1/44 : ℚ), (-2/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2736430117/10000000000000 : ℚ),(1368215059/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14278602973/2500000000000 : ℚ),(57114411893/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17818436677/2500000000000 : ℚ),(71273746709/10000000000000 : ℚ)⟩, ⟨(6406809651/1000000000000 : ℚ),(64068096511/10000000000000 : ℚ)⟩, ⟨(7615140576589/10000000000000 : ℚ),(761514057659/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(365323637/10000000000000 : ℚ),(182661819/5000000000000 : ℚ)⟩, ⟨(252590003/1000000000000 : ℚ),(2525900031/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-6582097723/16000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (1079419657129/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1393001012259/1339900000000000 : ℚ), (-27837470828781/12577000000000000 : ℚ), (-10243533769767/6718750000000 : ℚ)]
            pairSlope := ![(-24638495028411/523398437500000 : ℚ), (-41068360559607/786062500000000 : ℚ), (16962283769767/6718750000000 : ℚ)]
            pairLower := ![(-7097/44288 : ℚ), (-419/2720 : ℚ), (405/448 : ℚ)]
            pairUpper := ![(-1/44 : ℚ), (-2/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(470149837/2000000000000 : ℚ),(1175374593/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49064529869/10000000000000 : ℚ),(4906452987/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3251913841/500000000000 : ℚ),(65038276821/10000000000000 : ℚ)⟩, ⟨(29173872553/5000000000000 : ℚ),(58347745107/10000000000000 : ℚ)⟩, ⟨(3788408302159/5000000000000 : ℚ),(7576816604319/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(60469327/2000000000000 : ℚ),(75586659/2500000000000 : ℚ)⟩, ⟨(2166677309/10000000000000 : ℚ),(216667731/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-11/32 : ℚ)
      (.cell
        { offset := ![(-5373546437727/40000000000000 : ℚ), (-203034113846609/200000000000000 : ℚ), (-17/10 : ℚ), (-3378962599/8000000000000 : ℚ)]
          slope := ![(-21848207633829/40000000000000 : ℚ), (390313390323339/200000000000000 : ℚ), (27/10 : ℚ), (-580447399761/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-118781381726801/6950000000000000 : ℚ), (-1013527409377513/61230000000000000 : ℚ), (-2270315966069/1796875000000 : ℚ)]
          pairSlope := ![(-89853269983103/515820312500000 : ℚ), (-37390401693361/239179687500000 : ℚ), (4067190966069/1796875000000 : ℚ)]
          pairLower := ![(-513/1856 : ℚ), (-163/688 : ℚ), (461/576 : ℚ)]
          pairUpper := ![(-323/2816 : ℚ), (-371/2768 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(2985795791861/5000000000000 : ℚ),(5971591583723/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2484531321/10000000000000 : ℚ),(1242265661/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(903503218341/1250000000000 : ℚ),(7228025746729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53745129607/10000000000000 : ℚ),(6718141201/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(77641938577/2500000000000 : ℚ),(310567754309/10000000000000 : ℚ)⟩, ⟨(10242070313/500000000000 : ℚ),(204841406261/10000000000000 : ℚ)⟩, ⟨(5480898926589/10000000000000 : ℚ),(548089892659/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(28896061571/10000000000000 : ℚ),(7224015393/2500000000000 : ℚ)⟩, ⟨(11000213973/2500000000000 : ℚ),(44000855893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-10555240450479/80000000000000 : ℚ), (-82807877530921/80000000000000 : ℚ), (-7/4 : ℚ), (-29827563581/80000000000000 : ℚ)]
          slope := ![(-8492444888147/16000000000000 : ℚ), (157505561044931/80000000000000 : ℚ), (11/4 : ℚ), (-1013927876269/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-112769593534283/6950000000000000 : ℚ), (-1918654378214383/122460000000000000 : ℚ), (-363271948013/280761718750 : ℚ)]
          pairSlope := ![(-42314913449457/257910156250000 : ℚ), (-1121924165576467/7653750000000000 : ℚ), (644033666763/280761718750 : ℚ)]
          pairLower := ![(-513/1856 : ℚ), (-163/688 : ℚ), (461/576 : ℚ)]
          pairUpper := ![(-323/2816 : ℚ), (-371/2768 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(739356049383/1250000000000 : ℚ),(1182969679013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1065270127/5000000000000 : ℚ),(426108051/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(357967184193/500000000000 : ℚ),(7159343683861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46087630739/10000000000000 : ℚ),(2304381537/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(29122813657/1000000000000 : ℚ),(291228136571/10000000000000 : ℚ)⟩, ⟨(190610889033/10000000000000 : ℚ),(95305444517/5000000000000 : ℚ)⟩, ⟨(5420205036351/10000000000000 : ℚ),(84690703693/156250000000 : ℚ)⟩]
          upperPowers := ![⟨(6482718391/2500000000000 : ℚ),(5186174713/2000000000000 : ℚ)⟩, ⟨(1989717959/500000000000 : ℚ),(39794359181/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-2781848441/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (338357843649/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-26002139401779/5291500000000000 : ℚ), (-197858772431/66000000000000 : ℚ), (-180301710121541/156250000000000 : ℚ)]
            pairSlope := ![(-17888001550749/206699218750000 : ℚ), (-637256701577/10312500000000 : ℚ), (20728221814971/9765625000000 : ℚ)]
            pairLower := ![(-717/3712 : ℚ), (-5/32 : ℚ), (937/1152 : ℚ)]
            pairUpper := ![(-179/2816 : ℚ), (-19/346 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8181907/1000000000000 : ℚ),(81819071/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6265885993/10000000000000 : ℚ),(3132942997/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(23604249883/2000000000000 : ℚ),(14752656177/1250000000000 : ℚ)⟩, ⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2862498094167/5000000000000 : ℚ),(1144999237667/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5870769473/10000000000000 : ℚ),(2935384737/5000000000000 : ℚ)⟩, ⟨(988710769/2500000000000 : ℚ),(3954843077/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-922096109/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (110968258929/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5090629769911/1114000000000000 : ℚ), (-32262722839/11687500000000 : ℚ), (-92147141615211/78125000000000 : ℚ)]
            pairSlope := ![(-434811443363/5439453125000 : ℚ), (-1650813751287/29218750000000 : ℚ), (20964385285857/9765625000000 : ℚ)]
            pairLower := ![(-717/3712 : ℚ), (-5/32 : ℚ), (937/1152 : ℚ)]
            pairUpper := ![(-179/2816 : ℚ), (-19/346 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32932003/5000000000000 : ℚ),(65864007/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5044011769/10000000000000 : ℚ),(504401177/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2717664091/250000000000 : ℚ),(108706563641/10000000000000 : ℚ)⟩, ⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(1416542360057/2500000000000 : ℚ),(5666169440229/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1278780647/2500000000000 : ℚ),(5115122589/10000000000000 : ℚ)⟩, ⟨(27365483/80000000000 : ℚ),(53448209/156250000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-41568424779/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (1857086970759/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-135505937528287/64250000000000000 : ℚ), (-197858772431/66000000000000 : ℚ), (-12518176505587/8398437500000 : ℚ)]
            pairSlope := ![(-1906657841451/31372070312500 : ℚ), (-637256701577/10312500000000 : ℚ), (20916614005587/8398437500000 : ℚ)]
            pairLower := ![(-3743/22272 : ℚ), (-5/32 : ℚ), (2089/2304 : ℚ)]
            pairUpper := ![(-13/352 : ℚ), (-19/346 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1222600727/10000000000000 : ℚ),(152825091/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17195249729/5000000000000 : ℚ),(34390499459/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2532757829/312500000000 : ℚ),(81048250529/10000000000000 : ℚ)⟩, ⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(1918982944289/2500000000000 : ℚ),(7675931777157/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(169391601/1250000000000 : ℚ),(1355132809/10000000000000 : ℚ)⟩, ⟨(988710769/2500000000000 : ℚ),(3954843077/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-14486217253/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (640329444117/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-623452012346223/321250000000000000 : ℚ), (-32262722839/11687500000000 : ℚ), (-6427861972091/4199218750000 : ℚ)]
            pairSlope := ![(-34923220209141/627441406250000 : ℚ), (-1650813751287/29218750000000 : ℚ), (10627080722091/4199218750000 : ℚ)]
            pairLower := ![(-3743/22272 : ℚ), (-5/32 : ℚ), (2089/2304 : ℚ)]
            pairUpper := ![(-13/352 : ℚ), (-19/346 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(517364901/5000000000000 : ℚ),(1034729803/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29105883823/10000000000000 : ℚ),(1819117739/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(37066935267/5000000000000 : ℚ),(14826774107/2000000000000 : ℚ)⟩, ⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(7638426506201/10000000000000 : ℚ),(3819213253101/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(287271077/2500000000000 : ℚ),(1149084309/10000000000000 : ℚ)⟩, ⟨(27365483/80000000000 : ℚ),(53448209/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.cell
    { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-267043278951/200000000000000 : ℚ)]
      slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (-1198087233237/40000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-838363118389/42000000000000 : ℚ), (-3604521687933/670000000000000 : ℚ), (-362467501236357/505000000000000 : ℚ)]
      pairSlope := ![(-715857154727/3281250000000 : ℚ), (-2336350671567/20937500000000 : ℚ), (25346272934931/15781250000000 : ℚ)]
      pairLower := ![(-239/704 : ℚ), (-85/352 : ℚ), (255/416 : ℚ)]
      pairUpper := ![(-71/704 : ℚ), (-9/176 : ℚ), (89/104 : ℚ)]
      anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1570842817/2000000000000 : ℚ),(3927107043/5000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110934003077/10000000000000 : ℚ),(55467001539/5000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(541038478217/10000000000000 : ℚ),(270519239109/5000000000000 : ℚ)⟩, ⟨(43131633247/2000000000000 : ℚ),(53914541559/2500000000000 : ℚ)⟩, ⟨(533502538411/2000000000000 : ℚ),(333439086507/1250000000000 : ℚ)⟩]
      upperPowers := ![⟨(20415092961/10000000000000 : ℚ),(10207546481/5000000000000 : ℚ)⟩, ⟨(1631325319/5000000000000 : ℚ),(3262650639/10000000000000 : ℚ)⟩, ⟨(6566939297429/10000000000000 : ℚ),(656693929743/1000000000000 : ℚ)⟩] }
    { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-96323592803/80000000000000 : ℚ)]
      slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (-2137909259233/80000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-3204338648659/168000000000000 : ℚ), (-3376599930949/670000000000000 : ℚ), (-367450558981983/505000000000000 : ℚ)]
      pairSlope := ![(-2719125550427/13125000000000 : ℚ), (-2178611325737/20937500000000 : ℚ), (50868589317481/31562500000000 : ℚ)]
      pairLower := ![(-239/704 : ℚ), (-85/352 : ℚ), (255/416 : ℚ)]
      pairUpper := ![(-71/704 : ℚ), (-9/176 : ℚ), (89/104 : ℚ)]
      anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6880256627/10000000000000 : ℚ),(1720064157/2500000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97177693601/10000000000000 : ℚ),(48588846801/5000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(512589156791/10000000000000 : ℚ),(64073644599/1250000000000 : ℚ)⟩, ⟨(200867521637/10000000000000 : ℚ),(100433760819/5000000000000 : ℚ)⟩, ⟨(162689248973/625000000000 : ℚ),(2603027983569/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(18202693077/10000000000000 : ℚ),(9101346539/5000000000000 : ℚ)⟩, ⟨(281194657/1000000000000 : ℚ),(2811946571/10000000000000 : ℚ)⟩, ⟨(1303199278521/2000000000000 : ℚ),(3257998196303/5000000000000 : ℚ)⟩] }
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (63/64 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (63/64 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 2 (-11/32 : ℚ)
    (.cell
      { offset := ![(-5373546437727/40000000000000 : ℚ), (-203034113846609/200000000000000 : ℚ), (-17/10 : ℚ), (-157159982579/200000000000000 : ℚ)]
        slope := ![(-21848207633829/40000000000000 : ℚ), (390313390323339/200000000000000 : ℚ), (27/10 : ℚ), (-858069995211/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-688938658171201/32425000000000000 : ℚ), (-240115865605977/14870000000000000 : ℚ), (-16052890054239/12578125000000 : ℚ)]
        pairSlope := ![(-24652036348071/126660156250000 : ℚ), (-54157951241537/348515625000000 : ℚ), (28631015054239/12578125000000 : ℚ)]
        pairLower := ![(-67/232 : ℚ), (-111/464 : ℚ), (671/832 : ℚ)]
        pairUpper := ![(-183/1408 : ℚ), (-183/1408 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(2985795791861/5000000000000 : ℚ),(5971591583723/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4622352427/10000000000000 : ℚ),(1155588107/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(903503218341/1250000000000 : ℚ),(7228025746729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39725462741/5000000000000 : ℚ),(79450925483/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(69922090433/2000000000000 : ℚ),(174805226083/5000000000000 : ℚ)⟩, ⟨(6570879711/312500000000 : ℚ),(210268150753/10000000000000 : ℚ)⟩, ⟨(5595228453193/10000000000000 : ℚ),(2797614226597/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(40494008929/10000000000000 : ℚ),(4049400893/1000000000000 : ℚ)⟩, ⟨(40494008929/10000000000000 : ℚ),(4049400893/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-10555240450479/80000000000000 : ℚ), (-82807877530921/80000000000000 : ℚ), (-7/4 : ℚ), (-11226885437/16000000000000 : ℚ)]
        slope := ![(-8492444888147/16000000000000 : ℚ), (157505561044931/80000000000000 : ℚ), (11/4 : ℚ), (-1516211708341/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1312472170396173/64850000000000000 : ℚ), (-28403853492921/1858750000000000 : ℚ), (-32883753181563/25156250000000 : ℚ)]
        pairSlope := ![(-46572852367833/253320312500000 : ℚ), (-16927087847571/116171875000000 : ℚ), (58040003181563/25156250000000 : ℚ)]
        pairLower := ![(-67/232 : ℚ), (-111/464 : ℚ), (671/832 : ℚ)]
        pairUpper := ![(-183/1408 : ℚ), (-183/1408 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(739356049383/1250000000000 : ℚ),(1182969679013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(200480097/500000000000 : ℚ),(4009601941/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(357967184193/500000000000 : ℚ),(7159343683861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13783742803/2000000000000 : ℚ),(2153709813/312500000000 : ℚ)⟩]
        lowerPowers := ![⟨(164279644099/5000000000000 : ℚ),(328559288199/10000000000000 : ℚ)⟩, ⟨(195755397311/10000000000000 : ℚ),(3058678083/156250000000 : ℚ)⟩, ⟨(691923046331/1250000000000 : ℚ),(5535384370649/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(4570810423/1250000000000 : ℚ),(7313296677/2000000000000 : ℚ)⟩, ⟨(4570810423/1250000000000 : ℚ),(7313296677/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 1 (1/2 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-94876211/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (40327241499/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5116571057243/658000000000000 : ℚ), (-653677187937/248000000000000 : ℚ), (-3827819420044951/3190000000000000 : ℚ)]
            pairSlope := ![(-10840534353267/102812500000000 : ℚ), (-4489166756459/77500000000000 : ℚ), (2708664286237/1246093750000 : ℚ)]
            pairLower := ![(-95/464 : ℚ), (-17/112 : ℚ), (213/256 : ℚ)]
            pairUpper := ![(-241/2784 : ℚ), (-9/176 : ℚ), (193/208 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111619/400000000000 : ℚ),(697619/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5834381/78125000000 : ℚ),(746800769/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(69059780097/5000000000000 : ℚ),(27623912039/2000000000000 : ℚ)⟩, ⟨(12312703521/2000000000000 : ℚ),(30781758803/5000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13515717053/10000000000000 : ℚ),(6757858527/5000000000000 : ℚ)⟩, ⟨(1631325319/5000000000000 : ℚ),(3262650639/10000000000000 : ℚ)⟩, ⟨(163404392083/200000000000 : ℚ),(8170219604151/10000000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-29541341/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (2484740863/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-15912430103/2187500000000 : ℚ), (-600753247241/248000000000000 : ℚ), (-195766557264253/159500000000000 : ℚ)]
            pairSlope := ![(-214039133649/2187500000000 : ℚ), (-4097435969011/77500000000000 : ℚ), (27414068367231/12460937500000 : ℚ)]
            pairLower := ![(-95/464 : ℚ), (-17/112 : ℚ), (213/256 : ℚ)]
            pairUpper := ![(-241/2784 : ℚ), (-9/176 : ℚ), (193/208 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1055047/5000000000000 : ℚ),(422019/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70589229/1250000000000 : ℚ),(564713833/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(127589656441/10000000000000 : ℚ),(63794828221/5000000000000 : ℚ)⟩, ⟨(56025400713/10000000000000 : ℚ),(28012700357/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(186864373/156250000000 : ℚ),(11959319873/10000000000000 : ℚ)⟩, ⟨(281194657/1000000000000 : ℚ),(2811946571/10000000000000 : ℚ)⟩, ⟨(8139700561683/10000000000000 : ℚ),(2034925140421/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-14064322523/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (938642820867/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-293063738097/65900000000000 : ℚ), (-653677187937/248000000000000 : ℚ), (-253810400809/167968750000 : ℚ)]
            pairSlope := ![(-8185528428681/102968750000000 : ℚ), (-4489166756459/77500000000000 : ℚ), (421779150809/167968750000 : ℚ)]
            pairLower := ![(-337/1856 : ℚ), (-17/112 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-11/174 : ℚ), (-9/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(413656543/10000000000000 : ℚ),(12926767/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(869113723/500000000000 : ℚ),(17382274461/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(49935593113/5000000000000 : ℚ),(99871186227/10000000000000 : ℚ)⟩, ⟨(12312703521/2000000000000 : ℚ),(30781758803/5000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5784652563/10000000000000 : ℚ),(1446163141/2500000000000 : ℚ)⟩, ⟨(1631325319/5000000000000 : ℚ),(3262650639/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-960781421/16000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (317216631171/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1359300375707/329500000000000 : ℚ), (-600753247241/248000000000000 : ℚ), (-260717465373/167968750000 : ℚ)]
            pairSlope := ![(-1507992654909/20593750000000 : ℚ), (-4097435969011/77500000000000 : ℚ), (428686215373/167968750000 : ℚ)]
            pairLower := ![(-337/1856 : ℚ), (-17/112 : ℚ), (469/512 : ℚ)]
            pairUpper := ![(-11/174 : ℚ), (-9/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17156811/500000000000 : ℚ),(343136221/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(720946889/500000000000 : ℚ),(14418937781/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(45852477777/5000000000000 : ℚ),(18340991111/2000000000000 : ℚ)⟩, ⟨(56025400713/10000000000000 : ℚ),(28012700357/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5038711019/10000000000000 : ℚ),(251935551/500000000000 : ℚ)⟩, ⟨(281194657/1000000000000 : ℚ),(2811946571/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-15560127/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (12919572711/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-78095282925313/12200000000000000 : ℚ), (-2401936602687/662500000000000 : ℚ), (-165981999026713/142500000000000 : ℚ)]
            pairSlope := ![(-9221040251269/95312500000000 : ℚ), (-5507040355671/82812500000000 : ℚ), (1900900876277/890625000000 : ℚ)]
            pairLower := ![(-179/896 : ℚ), (-147/928 : ℚ), (1363/1664 : ℚ)]
            pairUpper := ![(-107/1408 : ℚ), (-11/174 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(457649/10000000000000 : ℚ),(9153/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119625673/5000000000000 : ℚ),(239251347/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(129262204273/10000000000000 : ℚ),(64631102137/5000000000000 : ℚ)⟩, ⟨(17270991749/2500000000000 : ℚ),(69083966997/10000000000000 : ℚ)⟩, ⟨(2917392390309/5000000000000 : ℚ),(5834784780619/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1188554347/1250000000000 : ℚ),(9508434777/10000000000000 : ℚ)⟩, ⟨(5784652563/10000000000000 : ℚ),(1446163141/2500000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-937081/16000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (769823241/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-72867928846277/12200000000000000 : ℚ), (-2216642874253/662500000000000 : ℚ), (-254527853716523/213750000000000 : ℚ)]
            pairSlope := ![(-8539470899421/95312500000000 : ℚ), (-630368751993/10351562500000 : ℚ), (28842890885107/13359375000000 : ℚ)]
            pairLower := ![(-179/896 : ℚ), (-147/928 : ℚ), (1363/1664 : ℚ)]
            pairUpper := ![(-107/1408 : ℚ), (-11/174 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33467/1000000000000 : ℚ),(334671/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(174959827/10000000000000 : ℚ),(43739957/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(59630549711/5000000000000 : ℚ),(119261099423/10000000000000 : ℚ)⟩, ⟨(63003653731/10000000000000 : ℚ),(15750913433/2500000000000 : ℚ)⟩, ⟨(2888430834431/5000000000000 : ℚ),(5776861668863/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8358879949/10000000000000 : ℚ),(167177599/200000000000 : ℚ)⟩, ⟨(5038711019/10000000000000 : ℚ),(251935551/500000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-13115221567/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (898246211751/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1284570351127/390000000000000 : ℚ), (-2401936602687/662500000000000 : ℚ), (-17599568146763/11757812500000 : ℚ)]
            pairSlope := ![(-485310968329/6855468750000 : ℚ), (-5507040355671/82812500000000 : ℚ), (29357380646763/11757812500000 : ℚ)]
            pairLower := ![(-45/256 : ℚ), (-147/928 : ℚ), (3027/3328 : ℚ)]
            pairUpper := ![(-9/176 : ℚ), (-11/174 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385741809/10000000000000 : ℚ),(38574181/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8317094553/5000000000000 : ℚ),(16634189107/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22875252129/2500000000000 : ℚ),(91501008517/10000000000000 : ℚ)⟩, ⟨(17270991749/2500000000000 : ℚ),(69083966997/10000000000000 : ℚ)⟩, ⟨(967717493781/1250000000000 : ℚ),(7741739950249/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1631325319/5000000000000 : ℚ),(3262650639/10000000000000 : ℚ)⟩, ⟨(5784652563/10000000000000 : ℚ),(1446163141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-4473933293/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (303171986381/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-79164843389/26000000000000 : ℚ), (-2216642874253/662500000000000 : ℚ), (-18075482808037/11757812500000 : ℚ)]
            pairSlope := ![(-8257247823/126953125000 : ℚ), (-630368751993/10351562500000 : ℚ), (29833295308037/11757812500000 : ℚ)]
            pairLower := ![(-45/256 : ℚ), (-147/928 : ℚ), (3027/3328 : ℚ)]
            pairUpper := ![(-9/176 : ℚ), (-11/174 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159783331/5000000000000 : ℚ),(319566663/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2756108967/2000000000000 : ℚ),(3445136209/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41941553507/5000000000000 : ℚ),(16776621403/2000000000000 : ℚ)⟩, ⟨(63003653731/10000000000000 : ℚ),(15750913433/2500000000000 : ℚ)⟩, ⟨(154102622603/200000000000 : ℚ),(7705131130151/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(281194657/1000000000000 : ℚ),(2811946571/10000000000000 : ℚ)⟩, ⟨(5038711019/10000000000000 : ℚ),(251935551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 2 (-11/32 : ℚ)
    (.cell
      { offset := ![(-5373546437727/40000000000000 : ℚ), (-203034113846609/200000000000000 : ℚ), (-17/10 : ℚ), (-271291018631/200000000000000 : ℚ)]
        slope := ![(-21848207633829/40000000000000 : ℚ), (390313390323339/200000000000000 : ℚ), (27/10 : ℚ), (-1210051274571/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-61461914781/2500000000000 : ℚ), (-12759379217851/677500000000000 : ℚ), (-602717934733/467187500000 : ℚ)]
        pairSlope := ![(-1652774922469/7988281250000 : ℚ), (-885507117011/5292968750000 : ℚ), (1069905434733/467187500000 : ℚ)]
        pairLower := ![(-409/1408 : ℚ), (-85/352 : ℚ), (1301/1600 : ℚ)]
        pairUpper := ![(-409/2816 : ℚ), (-409/2816 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(2985795791861/5000000000000 : ℚ),(5971591583723/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1595829521/2000000000000 : ℚ),(3989573803/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(903503218341/1250000000000 : ℚ),(7228025746729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56020892341/5000000000000 : ℚ),(112041784683/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(355161403591/10000000000000 : ℚ),(44395175449/1250000000000 : ℚ)⟩, ⟨(43131633247/2000000000000 : ℚ),(53914541559/2500000000000 : ℚ)⟩, ⟨(5720378261067/10000000000000 : ℚ),(1430094565267/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(54656872233/10000000000000 : ℚ),(27328436117/5000000000000 : ℚ)⟩, ⟨(54656872233/10000000000000 : ℚ),(27328436117/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-10555240450479/80000000000000 : ℚ), (-82807877530921/80000000000000 : ℚ), (-7/4 : ℚ), (-97884372023/80000000000000 : ℚ)]
        slope := ![(-8492444888147/16000000000000 : ℚ), (157505561044931/80000000000000 : ℚ), (11/4 : ℚ), (-86395577939/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-58653057903/2500000000000 : ℚ), (-24203012618871/1355000000000000 : ℚ), (-2469735639559/1868750000000 : ℚ)]
        pairSlope := ![(-3126670874547/15976562500000 : ℚ), (-1663606411203/10585937500000 : ℚ), (4338485639559/1868750000000 : ℚ)]
        pairLower := ![(-409/1408 : ℚ), (-85/352 : ℚ), (1301/1600 : ℚ)]
        pairUpper := ![(-409/2816 : ℚ), (-409/2816 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(739356049383/1250000000000 : ℚ),(1182969679013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6991740857/10000000000000 : ℚ),(3495870429/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(357967184193/500000000000 : ℚ),(7159343683861/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12272099139/1250000000000 : ℚ),(98176793113/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(333873381941/10000000000000 : ℚ),(166936690971/5000000000000 : ℚ)⟩, ⟨(200867521637/10000000000000 : ℚ),(100433760819/5000000000000 : ℚ)⟩, ⟨(141537859011/250000000000 : ℚ),(5661514360441/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(12407643791/2500000000000 : ℚ),(9926115033/2000000000000 : ℚ)⟩, ⟨(12407643791/2500000000000 : ℚ),(9926115033/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 0 (127/128 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-67851507/40000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (-89953518303/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2316040152036983/288565000000000000 : ℚ), (-110494727021567/28990000000000000 : ℚ), (-3770598983252843/3190000000000000 : ℚ)]
            pairSlope := ![(-1928976027363/18035312500000 : ℚ), (-1232271127549/18118750000000 : ℚ), (2146986516383/996875000000 : ℚ)]
            pairLower := ![(-1151/5600 : ℚ), (-893/5600 : ℚ), (2641/3200 : ℚ)]
            pairUpper := ![(-249/2816 : ℚ), (-23/352 : ℚ), (37/40 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9978161/10000000000000 : ℚ),(4989081/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(832902947/5000000000000 : ℚ),(333161179/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(139571164137/10000000000000 : ℚ),(69785582069/5000000000000 : ℚ)⟩, ⟨(17584550641/2500000000000 : ℚ),(14067640513/2000000000000 : ℚ)⟩, ⟨(5954835130139/10000000000000 : ℚ),(297741756507/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(7156490271/5000000000000 : ℚ),(14312980543/10000000000000 : ℚ)⟩, ⟨(12351793/19531250000 : ℚ),(6324118017/10000000000000 : ℚ)⟩, ⟨(4050910823261/5000000000000 : ℚ),(8101821646523/10000000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-108155821/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (-28373857347/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2167543255449961/288565000000000000 : ℚ), (-102039609875691/28990000000000000 : ℚ), (-3855751538496057/3190000000000000 : ℚ)]
            pairSlope := ![(-179067094899/1803531250000 : ℚ), (-564517437407/9059375000000 : ℚ), (2172357347063/996875000000 : ℚ)]
            pairLower := ![(-1151/5600 : ℚ), (-893/5600 : ℚ), (2641/3200 : ℚ)]
            pairUpper := ![(-249/2816 : ℚ), (-23/352 : ℚ), (37/40 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3862707/5000000000000 : ℚ),(1545083/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322430197/2500000000000 : ℚ),(1289720789/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(25791111641/2000000000000 : ℚ),(64477779103/5000000000000 : ℚ)⟩, ⟨(32084438409/5000000000000 : ℚ),(64168876819/10000000000000 : ℚ)⟩, ⟨(5897944247953/10000000000000 : ℚ),(2948972123977/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2535644771/2000000000000 : ℚ),(792388991/625000000000 : ℚ)⟩, ⟨(551771449/1000000000000 : ℚ),(5517714491/10000000000000 : ℚ)⟩, ⟨(1008787699377/1250000000000 : ℚ),(8070301595017/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-3403768893/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (384192209403/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12016047235887/2577500000000000 : ℚ), (-110494727021567/28990000000000000 : ℚ), (-82084497687/54589843750 : ℚ)]
            pairSlope := ![(-1044222436191/12887500000000 : ℚ), (-1232271127549/18118750000000 : ℚ), (136674341437/54589843750 : ℚ)]
            pairLower := ![(-73/400 : ℚ), (-893/5600 : ℚ), (5841/6400 : ℚ)]
            pairUpper := ![(-23/352 : ℚ), (-23/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195529/19531250000 : ℚ),(100110849/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(444666909/625000000000 : ℚ),(1422934109/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(101253430397/10000000000000 : ℚ),(50626715199/5000000000000 : ℚ)⟩, ⟨(17584550641/2500000000000 : ℚ),(14067640513/2000000000000 : ℚ)⟩, ⟨(7813210537007/10000000000000 : ℚ),(488325658563/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(12351793/19531250000 : ℚ),(6324118017/10000000000000 : ℚ)⟩, ⟨(12351793/19531250000 : ℚ),(6324118017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-1132466871/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (126471827031/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-44612311923979/10310000000000000 : ℚ), (-102039609875691/28990000000000000 : ℚ), (-1348975305111/873437500000 : ℚ)]
            pairSlope := ![(-120285180697/1610937500000 : ℚ), (-564517437407/9059375000000 : ℚ), (2222412805111/873437500000 : ℚ)]
            pairLower := ![(-73/400 : ℚ), (-893/5600 : ℚ), (5841/6400 : ℚ)]
            pairUpper := ![(-23/352 : ℚ), (-23/352 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80890489/10000000000000 : ℚ),(8089049/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(574871941/1000000000000 : ℚ),(5748719411/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(46498922953/5000000000000 : ℚ),(92997845907/10000000000000 : ℚ)⟩, ⟨(32084438409/5000000000000 : ℚ),(64168876819/10000000000000 : ℚ)⟩, ⟨(972198399361/1250000000000 : ℚ),(7777587194889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(551771449/1000000000000 : ℚ),(5517714491/10000000000000 : ℚ)⟩, ⟨(551771449/1000000000000 : ℚ),(5517714491/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-2148550807/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (-287567272953/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2207281933611/251600000000000 : ℚ), (-87322083993/20000000000000 : ℚ), (-352716655131391/297500000000000 : ℚ)]
            pairSlope := ![(-1362039596291/12285156250000 : ℚ), (-179509451/2500000000 : ℚ), (358139983019/166015625000 : ℚ)]
            pairLower := ![(-581/2816 : ℚ), (-113/704 : ℚ), (5197/6272 : ℚ)]
            pairUpper := ![(-533/5632 : ℚ), (-51/704 : ℚ), (181/196 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63192669/10000000000000 : ℚ),(6319267/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5325319869/10000000000000 : ℚ),(532531987/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(70507839221/5000000000000 : ℚ),(141015678443/10000000000000 : ℚ)⟩, ⟨(14318437013/2000000000000 : ℚ),(35796092533/5000000000000 : ℚ)⟩, ⟨(6019161573011/10000000000000 : ℚ),(1504790393253/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(17193896961/10000000000000 : ℚ),(8596948481/5000000000000 : ℚ)⟩, ⟨(835590119/1000000000000 : ℚ),(8355901191/10000000000000 : ℚ)⟩, ⟨(8065675761691/10000000000000 : ℚ),(2016418940423/2500000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-708778921/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (-93860838577/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5170034594311/629000000000000 : ℚ), (-500793604779/124000000000000 : ℚ), (-1803499322687647/1487500000000000 : ℚ)]
            pairSlope := ![(-632682287831/6142578125000 : ℚ), (-638067313697/9687500000000 : ℚ), (7247760231229/3320312500000 : ℚ)]
            pairLower := ![(-581/2816 : ℚ), (-113/704 : ℚ), (5197/6272 : ℚ)]
            pairUpper := ![(-533/5632 : ℚ), (-51/704 : ℚ), (181/196 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6328383/1250000000000 : ℚ),(10125413/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4266401753/10000000000000 : ℚ),(2133200877/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26063010017/2000000000000 : ℚ),(65157525043/5000000000000 : ℚ)⟩, ⟨(65334249537/10000000000000 : ℚ),(32667124769/5000000000000 : ℚ)⟩, ⟨(5962842450933/10000000000000 : ℚ),(2981421225467/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15281906843/10000000000000 : ℚ),(3820476711/2500000000000 : ℚ)⟩, ⟨(732813011/1000000000000 : ℚ),(7328130111/10000000000000 : ℚ)⟩, ⟨(8033631088427/10000000000000 : ℚ),(2008407772107/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-689486401/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (140585885739/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-33242107039089/6250000000000000 : ℚ), (-87322083993/20000000000000 : ℚ), (-395587661626/262451171875 : ℚ)]
            pairSlope := ![(-1037034309113/12207031250000 : ℚ), (-179509451/2500000000 : ℚ), (658038833501/262451171875 : ℚ)]
            pairLower := ![(-1033/5632 : ℚ), (-113/704 : ℚ), (11469/12544 : ℚ)]
            pairUpper := ![(-51/704 : ℚ), (-51/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2027901/1000000000000 : ℚ),(20279011/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(325430291/1250000000000 : ℚ),(2603442329/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(102631747473/10000000000000 : ℚ),(51315873737/5000000000000 : ℚ)⟩, ⟨(14318437013/2000000000000 : ℚ),(35796092533/5000000000000 : ℚ)⟩, ⟨(7851301768159/10000000000000 : ℚ),(49070636051/62500000000 : ℚ)⟩]
            upperPowers := ![⟨(835590119/1000000000000 : ℚ),(8355901191/10000000000000 : ℚ)⟩, ⟨(835590119/1000000000000 : ℚ),(8355901191/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-222715161/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (44930948073/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1235971844721/250000000000000 : ℚ), (-500793604779/124000000000000 : ℚ), (-13002717519447/8398437500000 : ℚ)]
            pairSlope := ![(-38262073707/488281250000 : ℚ), (-638067313697/9687500000000 : ℚ), (21401155019447/8398437500000 : ℚ)]
            pairLower := ![(-1033/5632 : ℚ), (-113/704 : ℚ), (11469/12544 : ℚ)]
            pairUpper := ![(-51/704 : ℚ), (-51/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124283/78125000000 : ℚ),(636329/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2042315821/10000000000000 : ℚ),(1021157911/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18857477707/2000000000000 : ℚ),(11785923567/1250000000000 : ℚ)⟩, ⟨(65334249537/10000000000000 : ℚ),(32667124769/5000000000000 : ℚ)⟩, ⟨(1954052167871/2500000000000 : ℚ),(1563241734297/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(732813011/1000000000000 : ℚ),(7328130111/10000000000000 : ℚ)⟩, ⟨(732813011/1000000000000 : ℚ),(7328130111/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![15/16,0,-5/8,1/2] : Fin 4 → ℝ) i) ((![1,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![15/16,0,-5/8,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![15/16,0,-5/8,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart015
end

section
namespace HlawkaHalfFarEta12CoverPart030
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 1 (1/2 : ℚ)) 3 (1/2 : ℚ)) 0 (1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 2 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (3/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (3/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (3/8 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-41465260815203/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (143562713167683/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-24467691527943/2050000000000000 : ℚ), (-593948330343623/5772500000000000 : ℚ), (-747592846520873/1090000000000000 : ℚ)]
          pairSlope := ![(17649294491999/64062500000000 : ℚ), (48501811206123/90195312500000 : ℚ), (13418642887887/8515625000000 : ℚ)]
          pairLower := ![(3/68 : ℚ), (13/58 : ℚ), (7/12 : ℚ)]
          pairUpper := ![(67/152 : ℚ), (137/256 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1219566494563/10000000000000 : ℚ),(304891623641/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(664642190591/2500000000000 : ℚ),(531713752473/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(547511609/2500000000000 : ℚ),(2190046437/10000000000000 : ℚ)⟩, ⟨(176356498963/10000000000000 : ℚ),(44089124741/2500000000000 : ℚ)⟩, ⟨(1166662794073/5000000000000 : ℚ),(2333325588147/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(136878202337/1250000000000 : ℚ),(1095025618697/10000000000000 : ℚ)⟩, ⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-16421446108939/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (11250671737613/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-117689073707179/10250000000000000 : ℚ), (-145724528352757/1443125000000000 : ℚ), (-94678630145759/136250000000000 : ℚ)]
          pairSlope := ![(338893710663203/1281250000000000 : ℚ), (47220180146087/90195312500000 : ℚ), (3364951506759/2128906250000 : ℚ)]
          pairLower := ![(3/68 : ℚ), (13/58 : ℚ), (7/12 : ℚ)]
          pairUpper := ![(67/152 : ℚ), (137/256 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1172960436351/10000000000000 : ℚ),(9163753409/78125000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2556970849457/10000000000000 : ℚ),(1278485424729/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(187363047/1000000000000 : ℚ),(1873630471/10000000000000 : ℚ)⟩, ⟨(163650462319/10000000000000 : ℚ),(2045630779/125000000000 : ℚ)⟩, ⟨(2271282650023/10000000000000 : ℚ),(283910331253/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1051080165031/10000000000000 : ℚ),(131385020629/1250000000000 : ℚ)⟩, ⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-66524366481399/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (193331366082027/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-44916025949889/535000000000000 : ℚ), (-432138451897/2031250000000 : ℚ), (-76356881040103/94000000000000 : ℚ)]
          pairSlope := ![(33828793081003/66875000000000 : ℚ), (62980836898529/80234375000000 : ℚ), (12729108868917/7343750000000 : ℚ)]
          pairLower := ![(3/16 : ℚ), (79/232 : ℚ), (31/48 : ℚ)]
          pairUpper := ![(41/76 : ℚ), (79/128 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1956599014157/10000000000000 : ℚ),(978299507079/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3580210483/10000000000 : ℚ),(3580210483001/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(109095184963/2000000000000 : ℚ),(34092245301/625000000000 : ℚ)⟩, ⟨(1535660582071/5000000000000 : ℚ),(3071321164143/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1889381740869/10000000000000 : ℚ),(188938174087/1000000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-5315443732751/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (76420681132697/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-87993780086741/1070000000000000 : ℚ), (-27449916130893/130000000000000 : ℚ), (-387903290142557/470000000000000 : ℚ)]
          pairSlope := ![(32904120210963/66875000000000 : ℚ), (1935367390211/2507324218750 : ℚ), (3200407201449/1835937500000 : ℚ)]
          pairLower := ![(3/16 : ℚ), (79/232 : ℚ), (31/48 : ℚ)]
          pairUpper := ![(41/76 : ℚ), (79/128 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(379674552339/2000000000000 : ℚ),(59324148803/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3473667324213/10000000000000 : ℚ),(1736833662107/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(258435724127/5000000000000 : ℚ),(103374289651/2000000000000 : ℚ)⟩, ⟨(751227130303/2500000000000 : ℚ),(3004908521213/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(91598472527/500000000000 : ℚ),(1831969450541/10000000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (5/8 : ℚ)
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-76987356348153/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (211955738544117/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2057452357771/21750000000000 : ℚ), (-310444760309581/2235000000000000 : ℚ), (-1776921462073/1367187500000 : ℚ)]
            pairSlope := ![(6033961031689/10875000000000 : ℚ), (10564363202407/17460937500000 : ℚ), (3144108962073/1367187500000 : ℚ)]
            pairLower := ![(13/68 : ℚ), (2/7 : ℚ), (157/192 : ℚ)]
            pairUpper := ![(23/40 : ℚ), (137/256 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1132167005119/5000000000000 : ℚ),(2264334010239/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(785021253867/2000000000000 : ℚ),(490638283667/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(114781788339/10000000000000 : ℚ),(5739089417/500000000000 : ℚ)⟩, ⟨(339638004249/10000000000000 : ℚ),(1358552017/40000000000 : ℚ)⟩, ⟨(1161570943447/2000000000000 : ℚ),(1451963679309/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2244415093641/10000000000000 : ℚ),(1122207546821/5000000000000 : ℚ)⟩, ⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-30840611382403/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (84009529761267/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-48499030819273/522000000000000 : ℚ), (-611532823850633/4470000000000000 : ℚ), (-3641065469087/2734375000000 : ℚ)]
            pairSlope := ![(2207340314521/4078125000000 : ℚ), (5155206816011/8730468750000 : ℚ), (6375440469087/2734375000000 : ℚ)]
            pairLower := ![(13/68 : ℚ), (2/7 : ℚ), (157/192 : ℚ)]
            pairUpper := ![(23/40 : ℚ), (137/256 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2202900813027/10000000000000 : ℚ),(550725203257/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(954653747287/2500000000000 : ℚ),(3818614989149/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(52834148587/5000000000000 : ℚ),(4226731887/400000000000 : ℚ)⟩, ⟨(39877037897/1250000000000 : ℚ),(319016303177/10000000000000 : ℚ)⟩, ⟨(5749706353941/10000000000000 : ℚ),(2874853176971/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1091582531891/5000000000000 : ℚ),(2183165063783/10000000000000 : ℚ)⟩, ⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-104278610323521/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (256575477089493/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-55632243176557/270000000000000 : ℚ), (-64086725829149/251250000000000 : ℚ), (-3154911007007/2324218750000 : ℚ)]
            pairSlope := ![(2692506918061/3375000000000 : ℚ), (13403250883771/15703125000000 : ℚ), (5479129757007/2324218750000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (11/28 : ℚ), (649/768 : ℚ)]
            pairUpper := ![(13/20 : ℚ), (79/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(306701795069/1000000000000 : ℚ),(3067017950691/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4751397723879/10000000000000 : ℚ),(118784943097/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(802478795063/10000000000000 : ℚ),(100309849383/1250000000000 : ℚ)⟩, ⟨(6347246828661/10000000000000 : ℚ),(3173623414331/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(781278857061/2500000000000 : ℚ),(625023085649/2000000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-42008686270233/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (102267776289613/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2209536144131/10800000000000 : ℚ), (-255072773405729/1005000000000000 : ℚ), (-646943978299/464843750000 : ℚ)]
            pairSlope := ![(530071233877/675000000000 : ℚ), (13206175287319/15703125000000 : ℚ), (1111787728299/464843750000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (11/28 : ℚ), (649/768 : ℚ)]
            pairUpper := ![(13/20 : ℚ), (79/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23442347249/78125000000 : ℚ),(3000620447873/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4648535285891/10000000000000 : ℚ),(1162133821473/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(6294040905669/10000000000000 : ℚ),(629404090567/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1529261429717/5000000000000 : ℚ),(611704571887/2000000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-74156496547811/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (207014600778939/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10659709799437769/85080000000000000 : ℚ), (-6828785959279/76250000000000 : ℚ), (-3892193008657/3125000000000 : ℚ)]
            pairSlope := ![(3380455304265823/5317500000000000 : ℚ), (36466403638847/76250000000000 : ℚ), (7017193008657/3125000000000 : ℚ)]
            pairLower := ![(263/1168 : ℚ), (13/58 : ℚ), (19/24 : ℚ)]
            pairUpper := ![(185/304 : ℚ), (113/232 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17448587423/80000000000 : ℚ),(545268356969/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(239600232383/625000000000 : ℚ),(3833603718129/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(178560274717/10000000000000 : ℚ),(89280137359/5000000000000 : ℚ)⟩, ⟨(176356498963/10000000000000 : ℚ),(44089124741/2500000000000 : ℚ)⟩, ⟨(5321871327561/10000000000000 : ℚ),(2660935663781/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1307901371773/5000000000000 : ℚ),(2615802743547/10000000000000 : ℚ)⟩, ⟨(716909346703/5000000000000 : ℚ),(1433818693407/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-29685985835363/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (81994184699691/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-420493110749693/3403200000000000 : ℚ), (-6679004963251/76250000000000 : ℚ), (-3984895650151/3125000000000 : ℚ)]
            pairSlope := ![(661851252443087/1063500000000000 : ℚ), (17682950185753/38125000000000 : ℚ), (7109895650151/3125000000000 : ℚ)]
            pairLower := ![(263/1168 : ℚ), (13/58 : ℚ), (19/24 : ℚ)]
            pairUpper := ![(185/304 : ℚ), (113/232 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2120427559667/10000000000000 : ℚ),(530106889917/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46587604943/125000000000 : ℚ),(3727008395441/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165733572019/10000000000000 : ℚ),(8286678601/500000000000 : ℚ)⟩, ⟨(163650462319/10000000000000 : ℚ),(2045630779/125000000000 : ℚ)⟩, ⟨(1052013913313/2000000000000 : ℚ),(2630034783283/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(637910729381/2500000000000 : ℚ),(102065716701/400000000000 : ℚ)⟩, ⟨(1383164268233/10000000000000 : ℚ),(691582134117/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-101399010739377/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (252091320831477/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-24310994633608613/99490000000000000 : ℚ), (-21275296858847/110000000000000 : ℚ), (-1740667566641/1328125000000 : ℚ)]
            pairSlope := ![(681390050073467/777265625000000 : ℚ), (10012537074973/13750000000000 : ℚ), (3068792566641/1328125000000 : ℚ)]
            pairLower := ![(1595/4672 : ℚ), (79/232 : ℚ), (79/96 : ℚ)]
            pairUpper := ![(103/152 : ℚ), (67/116 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1491161922637/5000000000000 : ℚ),(119292953811/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(186734311727/400000000000 : ℚ),(583544724147/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17165095561/312500000000 : ℚ),(549283057953/10000000000000 : ℚ)⟩, ⟨(109095184963/2000000000000 : ℚ),(34092245301/625000000000 : ℚ)⟩, ⟨(5908276577811/10000000000000 : ℚ),(1477069144453/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1748448414499/5000000000000 : ℚ),(3496896828999/10000000000000 : ℚ)⟩, ⟨(4543550841/20000000000 : ℚ),(2271775420501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-40827460751067/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (20085670954899/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-36309760552531487/149235000000000000 : ℚ), (-411527035177/2148437500000 : ℚ), (-7134560137601/5312500000000 : ℚ)]
            pairSlope := ![(4034737779213191/4663593750000000 : ℚ), (49108692014187/68750000000000 : ℚ), (12447060137601/5312500000000 : ℚ)]
            pairLower := ![(1595/4672 : ℚ), (79/232 : ℚ), (79/96 : ℚ)]
            pairUpper := ![(103/152 : ℚ), (67/116 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2916247196503/10000000000000 : ℚ),(364530899563/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2282462608511/5000000000000 : ℚ),(4564925217023/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(16267061861/312500000000 : ℚ),(520545979553/10000000000000 : ℚ)⟩, ⟨(258435724127/5000000000000 : ℚ),(103374289651/2000000000000 : ℚ)⟩, ⟨(1462744988533/2500000000000 : ℚ),(5850979954133/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(685902675249/2000000000000 : ℚ),(1714756688123/5000000000000 : ℚ)⟩, ⟨(2210274621157/10000000000000 : ℚ),(1105137310579/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-73269734314643/200000000000000 : ℚ), (-17/10 : ℚ), (-5273306552719/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (41090499276471/40000000000000 : ℚ), (27/10 : ℚ), (107953497076203/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(17328535681129/13985000000000000 : ℚ), (-434491311743/10000000000000 : ℚ), (-246990560296499/355000000000000 : ℚ)]
          pairSlope := ![(38942403080841/218515625000000 : ℚ), (26921298133/78125000000 : ℚ), (4401899935577/2773437500000 : ℚ)]
          pairLower := ![(-1/144 : ℚ), (9/64 : ℚ), (151/256 : ℚ)]
          pairUpper := ![(305/832 : ℚ), (7/16 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2154992185723/10000000000000 : ℚ),(538748046431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(775486257751/10000000000000 : ℚ),(96935782219/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(951168964733/2500000000000 : ℚ),(3804675858933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(249892354343/1250000000000 : ℚ),(399827766949/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14873777/10000000000000 : ℚ),(7436889/5000000000000 : ℚ)⟩, ⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(665696977723/10000000000000 : ℚ),(166424244431/2500000000000 : ℚ)⟩, ⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-29324467680071/80000000000000 : ℚ), (-7/4 : ℚ), (-10354728098187/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (81357340873941/80000000000000 : ℚ), (11/4 : ℚ), (8389424881343/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(32954038160447/27970000000000000 : ℚ), (-7995310790427/190000000000000 : ℚ), (-250294318241449/355000000000000 : ℚ)]
          pairSlope := ![(74073576565053/437031250000000 : ℚ), (492118969959/1484375000000 : ℚ), (4416209221957/2773437500000 : ℚ)]
          pairLower := ![(-1/144 : ℚ), (9/64 : ℚ), (151/256 : ℚ)]
          pairUpper := ![(305/832 : ℚ), (7/16 : ℚ), (111/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2094604834289/10000000000000 : ℚ),(209460483429/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(739623435583/10000000000000 : ℚ),(11556616181/156250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(739612189763/2000000000000 : ℚ),(231128809301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238335934129/1250000000000 : ℚ),(1906687473033/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5800603/5000000000000 : ℚ),(11601207/10000000000000 : ℚ)⟩, ⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(126623818643/2000000000000 : ℚ),(19784971663/312500000000 : ℚ)⟩, ⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-48776594636801/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (159018478426917/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10015097827769/195546875000000 : ℚ), (-754249984280037/5815000000000000 : ℚ), (-1006178102068033/1225000000000000 : ℚ)]
          pairSlope := ![(9595355876847/24443359375000 : ℚ), (13376533060929/22714843750000 : ℚ), (4171462478413/2392578125000 : ℚ)]
          pairLower := ![(83/576 : ℚ), (69/256 : ℚ), (667/1024 : ℚ)]
          pairUpper := ![(199/416 : ℚ), (73/136 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143460572461/1000000000000 : ℚ),(1434605724611/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(588957327507/2000000000000 : ℚ),(92024582423/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(53502015663/10000000000000 : ℚ),(3343875979/625000000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(392861871921/1250000000000 : ℚ),(3142894975369/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1365687434719/10000000000000 : ℚ),(8535546467/62500000000 : ℚ)⟩, ⟨(1863874512929/10000000000000 : ℚ),(186387451293/1000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-19375125820691/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (2499887368847/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-155785639553497/3128750000000000 : ℚ), (-1484539731752631/11630000000000000 : ℚ), (-2044965786863939/2450000000000000 : ℚ)]
          pairSlope := ![(148319737859709/391093750000000 : ℚ), (26095492969961/45429687500000 : ℚ), (2097935705611/1196289062500 : ℚ)]
          pairLower := ![(83/576 : ℚ), (69/256 : ℚ), (667/1024 : ℚ)]
          pairUpper := ![(199/416 : ℚ), (73/136 : ℚ), (57/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1383937558619/10000000000000 : ℚ),(69196877931/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1420390550481/5000000000000 : ℚ),(2840781100963/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(379396181/78125000000 : ℚ),(48562711169/10000000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(1538123355961/5000000000000 : ℚ),(3076246711923/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(263250555669/2000000000000 : ℚ),(658126389173/5000000000000 : ℚ)⟩, ⟨(903391233069/5000000000000 : ℚ),(1806782466139/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-9780683229627/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (159278677225929/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-42670901573531/986000000000000 : ℚ), (-434491311743/10000000000000 : ℚ), (-642014362253/512695312500 : ℚ)]
          pairSlope := ![(15515495929791/38515625000000 : ℚ), (26921298133/78125000000 : ℚ), (1154709674753/512695312500 : ℚ)]
          pairLower := ![(11/96 : ℚ), (9/64 : ℚ), (407/512 : ℚ)]
          pairUpper := ![(53/104 : ℚ), (7/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1438335769061/10000000000000 : ℚ),(719167884531/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2949605133813/10000000000000 : ℚ),(1474802566907/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(405037133179/2500000000000 : ℚ),(1620148532717/10000000000000 : ℚ)⟩, ⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-19426436215379/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (62602457395159/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-207557293467491/4930000000000000 : ℚ), (-7995310790427/190000000000000 : ℚ), (-2629456385107/2050781250000 : ℚ)]
          pairSlope := ![(60083172657573/154062500000000 : ℚ), (492118969959/1484375000000 : ℚ), (4680237635107/2050781250000 : ℚ)]
          pairLower := ![(11/96 : ℚ), (9/64 : ℚ), (407/512 : ℚ)]
          pairUpper := ![(53/104 : ℚ), (7/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1387602586811/10000000000000 : ℚ),(346900646703/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1422783122617/5000000000000 : ℚ),(569113249047/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(391612879869/2500000000000 : ℚ),(1566451519477/10000000000000 : ℚ)⟩, ⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-74787105147413/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (208121262822099/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2370706824275149/17410000000000000 : ℚ), (-754249984280037/5815000000000000 : ℚ), (-573692175712/435791015625 : ℚ)]
          pairSlope := ![(43761078327681/68007812500000 : ℚ), (13376533060929/22714843750000 : ℚ), (1009483191337/435791015625 : ℚ)]
          pairLower := ![(95/384 : ℚ), (69/256 : ℚ), (1691/2048 : ℚ)]
          pairUpper := ![(31/52 : ℚ), (73/136 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(549905184907/2500000000000 : ℚ),(2199620739629/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(963524364917/2500000000000 : ℚ),(3854097459669/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2877858533/125000000000 : ℚ),(230228682641/10000000000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(5962067234651/10000000000000 : ℚ),(1490516808663/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1237193272799/5000000000000 : ℚ),(2474386545599/10000000000000 : ℚ)⟩, ⟨(1863874512929/10000000000000 : ℚ),(186387451293/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-29943123201023/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (82445437903279/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1169452243222259/8705000000000000 : ℚ), (-1484539731752631/11630000000000000 : ℚ), (-2351595948241/1743164062500 : ℚ)]
          pairSlope := ![(10708005027837/17001953125000 : ℚ), (26095492969961/45429687500000 : ℚ), (4094760010741/1743164062500 : ℚ)]
          pairLower := ![(95/384 : ℚ), (69/256 : ℚ), (1691/2048 : ℚ)]
          pairUpper := ![(31/52 : ℚ), (73/136 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2138794514357/10000000000000 : ℚ),(1069397257179/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1873759952347/5000000000000 : ℚ),(749503980939/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(214698518441/10000000000000 : ℚ),(107349259221/5000000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(2952619994629/5000000000000 : ℚ),(5905239989259/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(482242474061/2000000000000 : ℚ),(1205606185153/5000000000000 : ℚ)⟩, ⟨(903391233069/5000000000000 : ℚ),(1806782466139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 0 (3/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (3/8 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-23984311351971/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (20341019116773/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2304367713766421/111190000000000000 : ℚ), (-1263869206867/76000000000000 : ℚ), (-6762594957163981/15935000000000000 : ℚ)]
          pairSlope := ![(55397141388589/217167968750000 : ℚ), (6532483424441/23750000000000 : ℚ), (9118893461937/7780761718750 : ℚ)]
          pairLower := ![(9/104 : ℚ), (1/16 : ℚ), (23/48 : ℚ)]
          pairUpper := ![(1099/2816 : ℚ), (89/208 : ℚ), (3025/4096 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141084184423/2000000000000 : ℚ),(176355230529/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1883427695997/10000000000000 : ℚ),(941713847999/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3376018113/2500000000000 : ℚ),(13504072453/10000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1371872707969/10000000000000 : ℚ),(137187270797/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(394144633349/5000000000000 : ℚ),(788289266699/10000000000000 : ℚ)⟩, ⟨(5053031643/50000000000 : ℚ),(1010606328601/10000000000000 : ℚ)⟩, ⟨(1102875965487/2500000000000 : ℚ),(4411503861949/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-9402673181689/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (39449963205851/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-110591037684133/5559500000000000 : ℚ), (-486293690139/30400000000000 : ℚ), (-13584155089719779/31870000000000000 : ℚ)]
          pairSlope := ![(105836238451229/434335937500000 : ℚ), (12528436003551/47500000000000 : ℚ), (4534240215096/3890380859375 : ℚ)]
          pairLower := ![(9/104 : ℚ), (1/16 : ℚ), (23/48 : ℚ)]
          pairUpper := ![(1099/2816 : ℚ), (89/208 : ℚ), (3025/4096 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41976219561/625000000000 : ℚ),(671619512977/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44829503643/250000000000 : ℚ),(1793180145721/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(477953019/400000000000 : ℚ),(2987206369/2500000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(661162404759/5000000000000 : ℚ),(1322324809519/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(376031190539/5000000000000 : ℚ),(752062381079/10000000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(2172575809791/5000000000000 : ℚ),(4345151619583/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-38787955519093/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (137654451612873/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3582202605111723/56770000000000000 : ℚ), (-1263869206867/76000000000000 : ℚ), (-1500589888005129/2215000000000000 : ℚ)]
          pairSlope := ![(92965947388743/221757812500000 : ℚ), (6532483424441/23750000000000 : ℚ), (1668354689817/1081542968750 : ℚ)]
          pairLower := ![(71/416 : ℚ), (1/16 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(677/1408 : ℚ), (89/208 : ℚ), (1691/2048 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(285205555287/2500000000000 : ℚ),(1140822221149/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2549156511349/10000000000000 : ℚ),(50983130227/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5281114289/625000000000 : ℚ),(675982629/80000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(692360434513/5000000000000 : ℚ),(1384720869027/10000000000000 : ℚ)⟩, ⟨(5053031643/50000000000 : ℚ),(1010606328601/10000000000000 : ℚ)⟩, ⟨(5962067234651/10000000000000 : ℚ),(1490516808663/2500000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-15342180259697/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (53871647233877/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3489603427679349/56770000000000000 : ℚ), (-486293690139/30400000000000 : ℚ), (-3038857532118917/4430000000000000 : ℚ)]
          pairSlope := ![(89917722239631/221757812500000 : ℚ), (12528436003551/47500000000000 : ℚ), (1672051699397/1081542968750 : ℚ)]
          pairLower := ![(71/416 : ℚ), (1/16 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(677/1408 : ℚ), (89/208 : ℚ), (1691/2048 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(273967504637/2500000000000 : ℚ),(1095870018549/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2448711237903/10000000000000 : ℚ),(153044452369/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7734883907/1000000000000 : ℚ),(77348839071/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(41716854997/312500000000 : ℚ),(266987871981/2000000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(2952619994629/5000000000000 : ℚ),(5905239989259/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-57127362611593/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (175655104087383/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3097884636144107/28450000000000000 : ℚ), (-364901279099821/2762000000000000 : ℚ), (-1830264239181491/2610000000000000 : ℚ)]
          pairSlope := ![(125670847762473/222265625000000 : ℚ), (253929699982439/431562500000000 : ℚ), (404548903289/254882812500 : ℚ)]
          pairLower := ![(93/416 : ℚ), (59/212 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(731/1312 : ℚ), (55/104 : ℚ), (877/1024 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(840108273699/5000000000000 : ℚ),(1680216547399/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1626436148957/5000000000000 : ℚ),(650574459583/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(43781635107/2500000000000 : ℚ),(175126540429/10000000000000 : ℚ)⟩, ⟨(6327375413/200000000000 : ℚ),(316368770651/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(515342039469/2500000000000 : ℚ),(2061368157877/10000000000000 : ℚ)⟩, ⟨(895280756827/5000000000000 : ℚ),(358112302731/2000000000000 : ℚ)⟩, ⟨(3290478242649/5000000000000 : ℚ),(6580956485299/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-22758739525687/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (69238014756801/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3044668969040159/28450000000000000 : ℚ), (-1795525712821687/13810000000000000 : ℚ), (-370953587969431/522000000000000 : ℚ)]
          pairSlope := ![(15319327096177/27783203125000 : ℚ), (495272543511707/863125000000000 : ℚ), (1014578221469/637207031250 : ℚ)]
          pairLower := ![(93/416 : ℚ), (59/212 : ℚ), (77/128 : ℚ)]
          pairUpper := ![(731/1312 : ℚ), (55/104 : ℚ), (877/1024 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1625624251833/10000000000000 : ℚ),(812812125917/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(629436497789/2000000000000 : ℚ),(1573591244473/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8124402921/500000000000 : ℚ),(162488058421/10000000000000 : ℚ)⟩, ⟨(37096200267/1250000000000 : ℚ),(296769602137/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(500489244509/2500000000000 : ℚ),(2001956978037/10000000000000 : ℚ)⟩, ⟨(867212875831/5000000000000 : ℚ),(1734425751663/10000000000000 : ℚ)⟩, ⟨(1632540671519/2500000000000 : ℚ),(6530162686077/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-42841479962397/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (146544608724489/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15130093484610131/151655000000000000 : ℚ), (-290524163359307/3890000000000000 : ℚ), (-3322641551571119/6197500000000000 : ℚ)]
            pairSlope := ![(1198896082988967/2369609375000000 : ℚ), (1319673376383/3039062500000 : ℚ), (4031215884468/3026123046875 : ℚ)]
            pairLower := ![(633/2656 : ℚ), (13/64 : ℚ), (107/192 : ℚ)]
            pairUpper := ![(701/1408 : ℚ), (43/92 : ℚ), (3109/4096 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78752720519/625000000000 : ℚ),(252008705661/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2713789050453/10000000000000 : ℚ),(1356894525227/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8325958033/400000000000 : ℚ),(104074475413/5000000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(2062637371899/10000000000000 : ℚ),(20626373719/100000000000 : ℚ)⟩]
            upperPowers := ![⟨(47540254487/312500000000 : ℚ),(304257628717/2000000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(4750114628211/10000000000000 : ℚ),(1187528657053/2500000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-16976730596879/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (11491301922397/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14823069981583727/151655000000000000 : ℚ), (-141668754271279/1945000000000000 : ℚ), (-9053698683377/16750000000000 : ℚ)]
            pairSlope := ![(232889434148261/473921875000000 : ℚ), (1276537572133/3039062500000 : ℚ), (217448823531/163574218750 : ℚ)]
            pairLower := ![(633/2656 : ℚ), (13/64 : ℚ), (107/192 : ℚ)]
            pairUpper := ![(701/1408 : ℚ), (43/92 : ℚ), (3109/4096 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1212623614061/10000000000000 : ℚ),(606311807031/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2611659527817/10000000000000 : ℚ),(1305829763909/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(38749223477/2000000000000 : ℚ),(96873058693/5000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2003212445447/10000000000000 : ℚ),(250401555681/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(146915375237/1000000000000 : ℚ),(1469153752371/10000000000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(1171270317249/2500000000000 : ℚ),(4685081268997/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-128426369590001/200000000000000 : ℚ), (-17/10 : ℚ), (-60862865607917/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (292530257573211/200000000000000 : ℚ), (27/10 : ℚ), (182801925242199/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-52053731901189641/302570000000000000 : ℚ), (-290524163359307/3890000000000000 : ℚ), (-12192768447271/15600000000000 : ℚ)]
            pairSlope := ![(1626127051473441/2363828125000000 : ℚ), (1319673376383/3039062500000 : ℚ), (1434246258373/856933593750 : ℚ)]
            pairLower := ![(3331/10624 : ℚ), (13/64 : ℚ), (171/256 : ℚ)]
            pairUpper := ![(403/704 : ℚ), (43/92 : ℚ), (1719/2048 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(377724616441/1000000000000 : ℚ),(3777246164411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(223760535323/1250000000000 : ℚ),(358016856517/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(169288343503/312500000000 : ℚ),(5417226992097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1692610418909/5000000000000 : ℚ),(3385220837819/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(436489439527/10000000000000 : ℚ),(54561179941/1250000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(277196318423/1250000000000 : ℚ),(443514109477/2000000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(24345238333/39062500000 : ℚ),(6232381013249/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-51936566744969/80000000000000 : ℚ), (-7/4 : ℚ), (-4855073783971/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (117049517369983/80000000000000 : ℚ), (11/4 : ℚ), (72139646531029/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5146392320930599/30257000000000000 : ℚ), (-141668754271279/1945000000000000 : ℚ), (-154696834091747/195000000000000 : ℚ)]
            pairSlope := ![(796444611024711/1181914062500000 : ℚ), (1276537572133/3039062500000 : ℚ), (57626968363/34277343750 : ℚ)]
            pairLower := ![(3331/10624 : ℚ), (13/64 : ℚ), (171/256 : ℚ)]
            pairUpper := ![(403/704 : ℚ), (43/92 : ℚ), (1719/2048 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(463719345937/1250000000000 : ℚ),(3709754767497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(346790984569/2000000000000 : ℚ),(866977461423/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2660216303863/5000000000000 : ℚ),(5320432607727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3279074842319/10000000000000 : ℚ),(40988435529/125000000000 : ℚ)⟩]
            lowerPowers := ![⟨(411896469351/10000000000000 : ℚ),(51487058669/1250000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(431314501329/2000000000000 : ℚ),(1078286253323/5000000000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(6178048197003/10000000000000 : ℚ),(1544512049251/2500000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-15346404477883/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (76779370778751/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21632734160463/4205000000000000 : ℚ), (-15713455962803/5240000000000000 : ℚ), (-48812802859067/110000000000000 : ℚ)]
          pairSlope := ![(2749462009569/16425781250000 : ℚ), (110692941473737/655000000000000 : ℚ), (516161340597/429687500000 : ℚ)]
          pairLower := ![(1/32 : ℚ), (1/56 : ℚ), (63/128 : ℚ)]
          pairUpper := ![(929/2816 : ℚ), (79/232 : ℚ), (1333/1792 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(451364837583/10000000000000 : ℚ),(28210302349/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(710920099803/5000000000000 : ℚ),(1421840199607/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩, ⟨(92179125319/625000000000 : ℚ),(294973201021/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(100153070203/2000000000000 : ℚ),(62595668877/1250000000000 : ℚ)⟩, ⟨(109095184963/2000000000000 : ℚ),(34092245301/625000000000 : ℚ)⟩, ⟨(899619342863/2000000000000 : ℚ),(1124524178579/2500000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-5966774236833/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (29536383373893/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-41016103167459/8410000000000000 : ℚ), (-2980626273271/1048000000000000 : ℚ), (-402304842558037/902000000000000 : ℚ)]
          pairSlope := ![(65041452993/410644531250 : ℚ), (4195731310029/26200000000000 : ℚ), (658116347217/550537109375 : ℚ)]
          pairLower := ![(1/32 : ℚ), (1/56 : ℚ), (63/128 : ℚ)]
          pairUpper := ![(929/2816 : ℚ), (79/232 : ℚ), (1333/1792 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106549539943/2500000000000 : ℚ),(426198159773/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1342562880631/10000000000000 : ℚ),(167820360079/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(355876329927/2500000000000 : ℚ),(1423505319709/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(23687729173/500000000000 : ℚ),(473754583461/10000000000000 : ℚ)⟩, ⟨(258435724127/5000000000000 : ℚ),(103374289651/2000000000000 : ℚ)⟩, ⟨(44320371927/100000000000 : ℚ),(4432037192701/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-24997043512651/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (104388278951007/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4617971474563/172800000000000 : ℚ), (-15713455962803/5240000000000000 : ℚ), (-5239503659204237/7530000000000000 : ℚ)]
          pairSlope := ![(1914420057803/6750000000000 : ℚ), (110692941473737/655000000000000 : ℚ), (23038190439439/14707031250000 : ℚ)]
          pairLower := ![(13/128 : ℚ), (1/56 : ℚ), (317/512 : ℚ)]
          pairUpper := ![(575/1408 : ℚ), (79/232 : ℚ), (743/896 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(147041432427/2000000000000 : ℚ),(91900895267/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193311627687/1000000000000 : ℚ),(1933116276871/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩, ⟨(2740508247141/10000000000000 : ℚ),(1370254123571/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(111374566253/1250000000000 : ℚ),(35639861201/400000000000 : ℚ)⟩, ⟨(109095184963/2000000000000 : ℚ),(34092245301/625000000000 : ℚ)⟩, ⟨(3015839154959/5000000000000 : ℚ),(6031678309919/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-9807207234479/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (8104350992353/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-111162607184327/4320000000000000 : ℚ), (-2980626273271/1048000000000000 : ℚ), (-5307700180644553/7530000000000000 : ℚ)]
          pairSlope := ![(9167645996531/33750000000000 : ℚ), (4195731310029/26200000000000 : ℚ), (23099129829881/14707031250000 : ℚ)]
          pairLower := ![(13/128 : ℚ), (1/56 : ℚ), (317/512 : ℚ)]
          pairUpper := ![(575/1408 : ℚ), (79/232 : ℚ), (743/896 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(700514802461/10000000000000 : ℚ),(350257401231/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1841897952807/10000000000000 : ℚ),(230237244101/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(2675596248907/10000000000000 : ℚ),(668899062227/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(851979749363/10000000000000 : ℚ),(212994937341/2500000000000 : ℚ)⟩, ⟨(258435724127/5000000000000 : ℚ),(103374289651/2000000000000 : ℚ)⟩, ⟨(597547193889/1000000000000 : ℚ),(5975471938891/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-15346150789493/40000000000000 : ℚ), (-17/10 : ℚ), (-6882975907769/40000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (42302131308837/40000000000000 : ℚ), (27/10 : ℚ), (127667572724583/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-56561238071739/956000000000000 : ℚ), (-1064935153848761/18950000000000000 : ℚ), (-328101017722919/565000000000000 : ℚ)]
          pairSlope := ![(578885853161/1493750000000 : ℚ), (114603088209883/296093750000000 : ℚ), (38745275061/27587890625 : ℚ)]
          pairLower := ![(113/640 : ℚ), (37/224 : ℚ), (291/512 : ℚ)]
          pairUpper := ![(631/1408 : ℚ), (53/116 : ℚ), (101/128 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1128393440403/5000000000000 : ℚ),(2256786880807/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63262646211/625000000000 : ℚ),(1012202339377/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(3916864010077/10000000000000 : ℚ),(1958432005039/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1182107154857/5000000000000 : ℚ),(472842861943/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(23150793241/2500000000000 : ℚ),(18520634593/2000000000000 : ℚ)⟩, ⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩, ⟨(2175114760833/10000000000000 : ℚ),(1087557380417/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8946272703/78125000000 : ℚ),(229024581197/2000000000000 : ℚ)⟩, ⟨(75402942567/625000000000 : ℚ),(1206447081073/10000000000000 : ℚ)⟩, ⟨(5274736765713/10000000000000 : ℚ),(2637368382857/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-30735917863053/80000000000000 : ℚ), (-7/4 : ℚ), (-13582333726063/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (3353117470307/3200000000000 : ℚ), (11/4 : ℚ), (49852684242163/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1099498399336801/19120000000000000 : ℚ), (-517491502891829/9475000000000000 : ℚ), (-662604362471429/1130000000000000 : ℚ)]
          pairSlope := ![(11166821120697/29875000000000 : ℚ), (55287943581437/148046875000000 : ℚ), (3098096096683/2207031250000 : ℚ)]
          pairLower := ![(113/640 : ℚ), (37/224 : ℚ), (291/512 : ℚ)]
          pairUpper := ![(631/1408 : ℚ), (53/116 : ℚ), (101/128 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1097711352251/5000000000000 : ℚ),(2195422704503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(970166694717/10000000000000 : ℚ),(485083347359/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(238147547607/625000000000 : ℚ),(3810360761713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(566507775479/2500000000000 : ℚ),(2266031101917/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(42456168227/5000000000000 : ℚ),(16982467291/2000000000000 : ℚ)⟩, ⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(2114527448347/10000000000000 : ℚ),(528631862087/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1100077892881/10000000000000 : ℚ),(550038946441/5000000000000 : ℚ)⟩, ⟨(1160110001753/10000000000000 : ℚ),(580055000877/5000000000000 : ℚ)⟩, ⟨(521262354503/1000000000000 : ℚ),(5212623545031/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-128426369590001/200000000000000 : ℚ), (-17/10 : ℚ), (-47076989023031/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (292530257573211/200000000000000 : ℚ), (27/10 : ℚ), (155506853984499/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-802601062192619/7785000000000000 : ℚ), (-1064935153848761/18950000000000000 : ℚ), (-41038107864839/50000000000000 : ℚ)]
          pairSlope := ![(3971071301329/7602539062500 : ℚ), (114603088209883/296093750000000 : ℚ), (105465460621/61035156250 : ℚ)]
          pairLower := ![(121/512 : ℚ), (37/224 : ℚ), (1385/2048 : ℚ)]
          pairUpper := ![(361/704 : ℚ), (53/116 : ℚ), (55/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(377724616441/1000000000000 : ℚ),(3777246164411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(276923464841/2000000000000 : ℚ),(692308662103/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(169288343503/312500000000 : ℚ),(5417226992097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(719939138817/2500000000000 : ℚ),(2879756555269/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(203465886613/10000000000000 : ℚ),(101732943307/5000000000000 : ℚ)⟩, ⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩, ⟨(1738975731919/5000000000000 : ℚ),(3477951463839/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1647491814369/10000000000000 : ℚ),(164749181437/1000000000000 : ℚ)⟩, ⟨(75402942567/625000000000 : ℚ),(1206447081073/10000000000000 : ℚ)⟩, ⟨(1660478820617/2500000000000 : ℚ),(6641915282469/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-51936566744969/80000000000000 : ℚ), (-7/4 : ℚ), (-18687727647257/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (117049517369983/80000000000000 : ℚ), (11/4 : ℚ), (61076923854551/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1574072360828611/15570000000000000 : ℚ), (-517491502891829/9475000000000000 : ℚ), (-208464800724099/250000000000000 : ℚ)]
          pairSlope := ![(7722412548059/15205078125000 : ℚ), (55287943581437/148046875000000 : ℚ), (1060395485487/610351562500 : ℚ)]
          pairLower := ![(121/512 : ℚ), (37/224 : ℚ), (1385/2048 : ℚ)]
          pairUpper := ![(361/704 : ℚ), (53/116 : ℚ), (55/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(463719345937/1250000000000 : ℚ),(3709754767497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5214209723/39062500000 : ℚ),(1334837689089/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2660216303863/5000000000000 : ℚ),(5320432607727/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(277622381157/1000000000000 : ℚ),(2776223811571/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18930730623/1000000000000 : ℚ),(189307306231/10000000000000 : ℚ)⟩, ⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(3410589950231/10000000000000 : ℚ),(426323743779/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(199172789371/1250000000000 : ℚ),(1593382314969/10000000000000 : ℚ)⟩, ⟨(1160110001753/10000000000000 : ℚ),(580055000877/5000000000000 : ℚ)⟩, ⟨(1647944101673/2500000000000 : ℚ),(6591776406693/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 0 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (3/8 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-44612865233759/40000000000000 : ℚ), (-17/10 : ℚ), (-71392084938713/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (414133930292391/200000000000000 : ℚ), (27/10 : ℚ), (202121555081769/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2540417985848179/16305000000000000 : ℚ), (-21806006452401/477031250000000 : ℚ), (-232827547587/195312500000 : ℚ)]
          pairSlope := ![(722836768335227/1019062500000000 : ℚ), (654523055553289/1908125000000000 : ℚ), (428140047587/195312500000 : ℚ)]
          pairLower := ![(53/208 : ℚ), (8/53 : ℚ), (49/64 : ℚ)]
          pairUpper := ![(209/328 : ℚ), (89/208 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(6560715475551/10000000000000 : ℚ),(205022358611/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1049883602039/5000000000000 : ℚ),(2099767204079/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3834573428633/5000000000000 : ℚ),(7669146857267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3742991760773/10000000000000 : ℚ),(1871495880387/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(49865920371/2000000000000 : ℚ),(3895775029/156250000000 : ℚ)⟩, ⟨(60645435199/10000000000000 : ℚ),(37903397/6250000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2961662691293/10000000000000 : ℚ),(1480831345647/5000000000000 : ℚ)⟩, ⟨(5053031643/50000000000 : ℚ),(1010606328601/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-91135891633581/80000000000000 : ℚ), (-7/4 : ℚ), (-28559249976079/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (167409439556513/80000000000000 : ℚ), (11/4 : ℚ), (79999848732419/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-335130813940647/2174000000000000 : ℚ), (-1351506442290099/30530000000000000 : ℚ), (-952808743807/781250000000 : ℚ)]
          pairSlope := ![(473093747085453/679375000000000 : ℚ), (629356099033311/1908125000000000 : ℚ), (1734058743807/781250000000 : ℚ)]
          pairLower := ![(53/208 : ℚ), (8/53 : ℚ), (49/64 : ℚ)]
          pairUpper := ![(209/328 : ℚ), (89/208 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(3254853272627/5000000000000 : ℚ),(1301941309051/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2039946426861/10000000000000 : ℚ),(1019973213431/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(7609519979841/10000000000000 : ℚ),(3804759989921/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(909089190141/2500000000000 : ℚ),(727271352113/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(232854411533/10000000000000 : ℚ),(116427205767/5000000000000 : ℚ)⟩, ⟨(1724204779/312500000000 : ℚ),(55174552929/10000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(361958874907/1250000000000 : ℚ),(2895670999257/10000000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-56538762361247/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (34902679783491/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-25384056853099093/169747500000000000 : ℚ), (-1640647963559/133750000000000 : ℚ), (-9887622965361933/10007500000000000 : ℚ)]
            pairSlope := ![(85918838273521/132615234375000 : ℚ), (13725333727981/66875000000000 : ℚ), (9453916192923/4886474609375 : ℚ)]
            pairLower := ![(373/1328 : ℚ), (1/16 : ℚ), (71/96 : ℚ)]
            pairUpper := ![(1609/2816 : ℚ), (65/184 : ℚ), (7393/8192 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1662904775329/10000000000000 : ℚ),(166290477533/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1615864804791/5000000000000 : ℚ),(3231729609583/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(324323966851/10000000000000 : ℚ),(81080991713/2500000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(4428587321027/10000000000000 : ℚ),(1107146830257/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2206445287191/10000000000000 : ℚ),(275805660899/1250000000000 : ℚ)⟩, ⟨(602362519033/10000000000000 : ℚ),(301181259517/5000000000000 : ℚ)⟩, ⟨(1894973179667/2500000000000 : ℚ),(7579892718669/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-22519929899667/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (68774796863531/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7707948808051181/52230000000000000 : ℚ), (-3129299155193/267500000000000 : ℚ), (-20157881776835049/20015000000000000 : ℚ)]
            pairSlope := ![(129307593315241/204023437500000 : ℚ), (13039657558379/66875000000000 : ℚ), (9536423604483/4886474609375 : ℚ)]
            pairLower := ![(373/1328 : ℚ), (1/16 : ℚ), (71/96 : ℚ)]
            pairUpper := ![(1609/2816 : ℚ), (65/184 : ℚ), (7393/8192 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1608566421403/10000000000000 : ℚ),(402141605351/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39076589127/125000000000 : ℚ),(3126127130161/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76092979521/2500000000000 : ℚ),(60874383617/2000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(872458069349/2000000000000 : ℚ),(2181145173373/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(85822136881/400000000000 : ℚ),(1072776711013/5000000000000 : ℚ)⟩, ⟨(571824445473/10000000000000 : ℚ),(285912222737/5000000000000 : ℚ)⟩, ⟨(3770549107453/5000000000000 : ℚ),(7541098214907/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-82374638489109/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (221177014908057/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-22282871040175567/85480000000000000 : ℚ), (-1640647963559/133750000000000 : ℚ), (-68864388559/48828125000 : ℚ)]
            pairSlope := ![(2376618619809313/2671250000000000 : ℚ), (13725333727981/66875000000000 : ℚ), (117692513559/48828125000 : ℚ)]
            pairLower := ![(981/2656 : ℚ), (1/16 : ℚ), (167/192 : ℚ)]
            pairUpper := ![(233/352 : ℚ), (65/184 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(605695871243/2500000000000 : ℚ),(2422783484973/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(819174129289/2000000000000 : ℚ),(2047935323223/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(679345227937/10000000000000 : ℚ),(339672613969/5000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(6861532971759/10000000000000 : ℚ),(85769162147/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(1641216217369/5000000000000 : ℚ),(3282432434739/10000000000000 : ℚ)⟩, ⟨(602362519033/10000000000000 : ℚ),(301181259517/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-33040077617677/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (17554858274239/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5549470918042293/21370000000000000 : ℚ), (-3129299155193/267500000000000 : ℚ), (-2826115345777/1953125000000 : ℚ)]
            pairSlope := ![(458117088253/521728515625 : ℚ), (13039657558379/66875000000000 : ℚ), (4779240345777/1953125000000 : ℚ)]
            pairLower := ![(981/2656 : ℚ), (1/16 : ℚ), (167/192 : ℚ)]
            pairUpper := ![(233/352 : ℚ), (65/184 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1180002772059/5000000000000 : ℚ),(2360005544119/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(498717564609/1250000000000 : ℚ),(3989740516873/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12926845897/200000000000 : ℚ),(646342294851/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(6813839769481/10000000000000 : ℚ),(3406919884741/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(321541074157/1000000000000 : ℚ),(3215410741571/10000000000000 : ℚ)⟩, ⟨(571824445473/10000000000000 : ℚ),(285912222737/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-98569997474377/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (247639770300663/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2135844390089273/7610000000000000 : ℚ), (-364901279099821/2762000000000000 : ℚ), (-2518884696313/1992187500000 : ℚ)]
          pairSlope := ![(563142906094821/594531250000000 : ℚ), (253929699982439/431562500000000 : ℚ), (4511072196313/1992187500000 : ℚ)]
          pairLower := ![(305/832 : ℚ), (59/212 : ℚ), (205/256 : ℚ)]
          pairUpper := ![(115/164 : ℚ), (55/104 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1449558786387/5000000000000 : ℚ),(115964702911/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2292960836117/5000000000000 : ℚ),(917184334447/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(665696977723/10000000000000 : ℚ),(166424244431/2500000000000 : ℚ)⟩, ⟨(6327375413/200000000000 : ℚ),(316368770651/10000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1917678430967/5000000000000 : ℚ),(767071372387/2000000000000 : ℚ)⟩, ⟨(895280756827/5000000000000 : ℚ),(358112302731/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-39667590738437/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (98603259900827/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1278931372482397/4566000000000000 : ℚ), (-1795525712821687/13810000000000000 : ℚ), (-50578830391/39062500000 : ℚ)]
          pairSlope := ![(1670834111129729/1783593750000000 : ℚ), (495272543511707/863125000000000 : ℚ), (89641330391/39062500000 : ℚ)]
          pairLower := ![(305/832 : ℚ), (59/212 : ℚ), (205/256 : ℚ)]
          pairUpper := ![(115/164 : ℚ), (55/104 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1416699669229/5000000000000 : ℚ),(2833399338459/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(560245794891/1250000000000 : ℚ),(4481966359129/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(126623818643/2000000000000 : ℚ),(19784971663/312500000000 : ℚ)⟩, ⟨(37096200267/1250000000000 : ℚ),(296769602137/10000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(941973071207/2500000000000 : ℚ),(3767892284829/10000000000000 : ℚ)⟩, ⟨(867212875831/5000000000000 : ℚ),(1734425751663/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-83037248265907/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (222295536644193/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6770377381141659/25152500000000000 : ℚ), (-290524163359307/3890000000000000 : ℚ), (-3762196568356873/3466000000000000 : ℚ)]
            pairSlope := ![(87745265924547/98251953125000 : ℚ), (1319673376383/3039062500000 : ℚ), (4331614404684/2115478515625 : ℚ)]
            pairLower := ![(2065/5312 : ℚ), (13/64 : ℚ), (299/384 : ℚ)]
            pairUpper := ![(911/1408 : ℚ), (43/92 : ℚ), (3767/4096 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2442272007819/10000000000000 : ℚ),(122113600391/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4116584011929/10000000000000 : ℚ),(411658401193/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(779987013683/10000000000000 : ℚ),(194996753421/2500000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(508882952927/1000000000000 : ℚ),(5088829529271/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3086543839739/10000000000000 : ℚ),(154327191987/500000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(3988286232863/5000000000000 : ℚ),(7976572465727/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-33310789031391/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (88231267105553/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8094641481413497/30183000000000000 : ℚ), (-141668754271279/1945000000000000 : ℚ), (-4801770464931147/4332500000000000 : ℚ)]
            pairSlope := ![(2078063552208061/2358046875000000 : ℚ), (1276537572133/3039062500000 : ℚ), (8753047491639/4230957031250 : ℚ)]
            pairLower := ![(2065/5312 : ℚ), (13/64 : ℚ), (299/384 : ℚ)]
            pairUpper := ![(911/1408 : ℚ), (43/92 : ℚ), (3767/4096 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2379342073669/10000000000000 : ℚ),(237934207367/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4010512141161/10000000000000 : ℚ),(2005256070581/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(743995778779/10000000000000 : ℚ),(37199788939/500000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(5025565074211/10000000000000 : ℚ),(1256391268553/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(377509816297/1250000000000 : ℚ),(3020078530377/10000000000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(248226486607/312500000000 : ℚ),(317729902857/400000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-109713204162803/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (52983064910583/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-118632559030364747/301090000000000000 : ℚ), (-290524163359307/3890000000000000 : ℚ), (-4823124927707/3320312500000 : ℚ)]
            pairSlope := ![(527035367325511/470453125000000 : ℚ), (1319673376383/3039062500000 : ℚ), (8143437427707/3320312500000 : ℚ)]
            pairLower := ![(4929/10624 : ℚ), (13/64 : ℚ), (683/768 : ℚ)]
            pairUpper := ![(127/176 : ℚ), (43/92 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3226858945963/10000000000000 : ℚ),(806714736491/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1226459835893/2500000000000 : ℚ),(4905839343573/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1257393009501/10000000000000 : ℚ),(628696504751/5000000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(728552085743/1000000000000 : ℚ),(7285520857431/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(258979781921/625000000000 : ℚ),(4143676510737/10000000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-8847923235933/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (105691323338777/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14873912531316541/37636250000000000 : ℚ), (-141668754271279/1945000000000000 : ℚ), (-1237733229503/830078125000 : ℚ)]
            pairSlope := ![(2617202051319691/2352265625000000 : ℚ), (1276537572133/3039062500000 : ℚ), (2067811354503/830078125000 : ℚ)]
            pairLower := ![(4929/10624 : ℚ), (13/64 : ℚ), (683/768 : ℚ)]
            pairUpper := ![(127/176 : ℚ), (43/92 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(157998629213/500000000000 : ℚ),(3159972584261/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4804151060853/10000000000000 : ℚ),(2402075530427/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(302506414461/2500000000000 : ℚ),(242005131569/2000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(1448583638799/2000000000000 : ℚ),(1810729548499/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(4076621551951/10000000000000 : ℚ),(254788846997/625000000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 0 (7/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-42397720106009/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (5823481175487/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2047915510232347/24386000000000000 : ℚ), (-30861155580331/4555000000000000 : ℚ), (-872321127925517/858000000000000 : ℚ)]
            pairSlope := ![(44452455441889/95257812500000 : ℚ), (102537186590969/569375000000000 : ℚ), (825518767067/418945312500 : ℚ)]
            pairLower := ![(269/1264 : ℚ), (1/26 : ℚ), (191/256 : ℚ)]
            pairUpper := ![(1371/2816 : ℚ), (79/232 : ℚ), (2339/2560 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(623495883911/5000000000000 : ℚ),(1246991767823/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1348028049881/5000000000000 : ℚ),(2696056099763/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19165672793/1250000000000 : ℚ),(30665076469/2000000000000 : ℚ)⟩, ⟨(1512070221/10000000000000 : ℚ),(756035111/5000000000000 : ℚ)⟩, ⟨(2267316714177/5000000000000 : ℚ),(906926685671/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1432164721869/10000000000000 : ℚ),(143216472187/1000000000000 : ℚ)⟩, ⟨(109095184963/2000000000000 : ℚ),(34092245301/625000000000 : ℚ)⟩, ⟨(3918354248311/5000000000000 : ℚ),(7836708496623/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-16797643318243/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (57070061255977/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-25018707527881761/304825000000000000 : ℚ), (-29318817784409/4555000000000000 : ℚ), (-2224195774305647/2145000000000000 : ℚ)]
            pairSlope := ![(538618700077491/1190722656250000 : ℚ), (194376180037273/1138750000000000 : ℚ), (3332705100467/1675781250000 : ℚ)]
            pairLower := ![(269/1264 : ℚ), (1/26 : ℚ), (191/256 : ℚ)]
            pairUpper := ![(1371/2816 : ℚ), (79/232 : ℚ), (2339/2560 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1199831665587/10000000000000 : ℚ),(299957916397/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2594093693453/10000000000000 : ℚ),(1297046846727/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(141910430213/10000000000000 : ℚ),(70955215107/5000000000000 : ℚ)⟩, ⟨(256952761/2000000000000 : ℚ),(642381903/5000000000000 : ℚ)⟩, ⟨(4468706744243/10000000000000 : ℚ),(1117176686061/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1381539199091/10000000000000 : ℚ),(345384799773/2500000000000 : ℚ)⟩, ⟨(258435724127/5000000000000 : ℚ),(103374289651/2000000000000 : ℚ)⟩, ⟨(780141184471/1000000000000 : ℚ),(7801411844711/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-60593145826077/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (36458287971327/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-586579770856959/3829000000000000 : ℚ), (-30861155580331/4555000000000000 : ℚ), (-112461291933/79345703125 : ℚ)]
            pairSlope := ![(194509652465161/299140625000000 : ℚ), (102537186590969/569375000000000 : ℚ), (191806995058/79345703125 : ℚ)]
            pairLower := ![(733/2528 : ℚ), (1/26 : ℚ), (447/512 : ℚ)]
            pairUpper := ![(199/352 : ℚ), (79/232 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111384459239/625000000000 : ℚ),(71286053913/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(210985462797/625000000000 : ℚ),(3375767404753/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(353413100061/10000000000000 : ℚ),(176706550031/5000000000000 : ℚ)⟩, ⟨(1512070221/10000000000000 : ℚ),(756035111/5000000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(2144065827013/10000000000000 : ℚ),(1072032913507/5000000000000 : ℚ)⟩, ⟨(109095184963/2000000000000 : ℚ),(34092245301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-24165802536873/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (71932275620931/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11579078110515581/76580000000000000 : ℚ), (-29318817784409/4555000000000000 : ℚ), (-1846271651557/1269531250000 : ℚ)]
            pairSlope := ![(304426165155893/478625000000000 : ℚ), (194376180037273/1138750000000000 : ℚ), (3115802901557/1269531250000 : ℚ)]
            pairLower := ![(733/2528 : ℚ), (1/26 : ℚ), (447/512 : ℚ)]
            pairUpper := ![(199/352 : ℚ), (79/232 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215766094079/1250000000000 : ℚ),(1726128752633/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163482444593/500000000000 : ℚ),(3269648891861/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(166099755501/5000000000000 : ℚ),(332199511003/10000000000000 : ℚ)⟩, ⟨(256952761/2000000000000 : ℚ),(642381903/5000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2083788493487/10000000000000 : ℚ),(130236780843/625000000000 : ℚ)⟩, ⟨(258435724127/5000000000000 : ℚ),(103374289651/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-33495453651299/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (25101860247117/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9055137492541/160000000000000 : ℚ), (-2011804611379/812500000000000 : ℚ), (-756073353163983/737500000000000 : ℚ)]
            pairSlope := ![(948451205559/2500000000000 : ℚ), (56763913972787/406250000000000 : ℚ), (22817732632681/11523437500000 : ℚ)]
            pairLower := ![(11/64 : ℚ), (1/56 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(313/704 : ℚ), (37/122 : ℚ), (1639/1792 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(985160401507/10000000000000 : ℚ),(246290100377/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2324246319177/10000000000000 : ℚ),(1162123159589/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(224157630593/2000000000000 : ℚ),(560394076483/5000000000000 : ℚ)⟩, ⟨(399000198879/10000000000000 : ℚ),(2493751243/62500000000 : ℚ)⟩, ⟨(3929348643189/5000000000000 : ℚ),(7858697286379/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-13212841415981/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (48985333871837/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8795582836173/160000000000000 : ℚ), (-7589382250473/3250000000000000 : ℚ), (-3084915561345537/2950000000000000 : ℚ)]
            pairSlope := ![(182859626411/500000000000 : ℚ), (53480051775311/406250000000000 : ℚ), (5758139872149/2880859375000 : ℚ)]
            pairLower := ![(11/64 : ℚ), (1/56 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(313/704 : ℚ), (37/122 : ℚ), (1639/1792 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(471887193427/5000000000000 : ℚ),(188754877371/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2226606085083/10000000000000 : ℚ),(556651521271/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(538136091293/5000000000000 : ℚ),(1076272182587/10000000000000 : ℚ)⟩, ⟨(187946919179/5000000000000 : ℚ),(375893838359/10000000000000 : ℚ)⟩, ⟨(1955926885277/2500000000000 : ℚ),(7823707541109/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-47979505721109/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (157377321122697/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-416240265992533/3870000000000000 : ℚ), (-2011804611379/812500000000000 : ℚ), (-1776966636423/1250000000000 : ℚ)]
            pairSlope := ![(16140787182949/30234375000000 : ℚ), (56763913972787/406250000000000 : ℚ), (3026966636423/1250000000000 : ℚ)]
            pairLower := ![(31/128 : ℚ), (1/56 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(91/176 : ℚ), (37/122 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352790483243/2500000000000 : ℚ),(1411161932973/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(582878967121/2000000000000 : ℚ),(1457197417803/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(217375030177/10000000000000 : ℚ),(108687515089/5000000000000 : ℚ)⟩, ⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(105294957471/625000000000 : ℚ),(1684719319537/10000000000000 : ℚ)⟩, ⟨(399000198879/10000000000000 : ℚ),(2493751243/62500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-19052690446787/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (61833309618861/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-40843361742131/387000000000000 : ℚ), (-7589382250473/3250000000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
            pairSlope := ![(785160826549/1511718750000 : ℚ), (53480051775311/406250000000000 : ℚ), (1536683753763/625000000000 : ℚ)]
            pairLower := ![(31/128 : ℚ), (1/56 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(91/176 : ℚ), (37/122 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1360906460483/10000000000000 : ℚ),(340226615121/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112424199307/400000000000 : ℚ),(702651245669/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(202496369609/10000000000000 : ℚ),(20249636961/1000000000000 : ℚ)⟩, ⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1630061508789/10000000000000 : ℚ),(163006150879/1000000000000 : ℚ)⟩, ⟨(187946919179/5000000000000 : ℚ),(375893838359/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-71930242211739/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (203079526049007/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-15514997407237821/86157500000000000 : ℚ), (-24821535548477/310000000000000 : ℚ), (-2483238281093/1950683593750 : ℚ)]
          pairSlope := ![(98877013329509/134621093750000 : ℚ), (90221022839523/205375000000000 : ℚ), (4433921874843/1950683593750 : ℚ)]
          pairLower := ![(379/1280 : ℚ), (53/240 : ℚ), (3297/4096 : ℚ)]
          pairUpper := ![(103/166 : ℚ), (53/116 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2115595359167/10000000000000 : ℚ),(33056177487/156250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(376073196387/1000000000000 : ℚ),(3760731963871/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14959564141/400000000000 : ℚ),(186994551763/5000000000000 : ℚ)⟩, ⟨(169423830043/10000000000000 : ℚ),(42355957511/2500000000000 : ℚ)⟩, ⟨(1391519531289/2500000000000 : ℚ),(5566078125157/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2756567737971/10000000000000 : ℚ),(689141934493/2500000000000 : ℚ)⟩, ⟨(75402942567/625000000000 : ℚ),(1206447081073/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-28778533051237/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (80390193383247/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-61470766384202003/344630000000000000 : ℚ), (-12108578295213/155000000000000 : ℚ), (-2543303212521/1950683593750 : ℚ)]
          pairSlope := ![(194191575941927/269242187500000 : ℚ), (1090772770437/2567187500000 : ℚ), (4493986806271/1950683593750 : ℚ)]
          pairLower := ![(379/1280 : ℚ), (53/240 : ℚ), (3297/4096 : ℚ)]
          pairUpper := ![(103/166 : ℚ), (53/116 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1027804751829/5000000000000 : ℚ),(2055609503659/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1827049849619/5000000000000 : ℚ),(3654099699239/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(351909029909/10000000000000 : ℚ),(35190902991/1000000000000 : ℚ)⟩, ⟨(157100557673/10000000000000 : ℚ),(78550278837/5000000000000 : ℚ)⟩, ⟨(10753932019/19531250000 : ℚ),(5506013193729/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1345783285689/5000000000000 : ℚ),(2691566571379/10000000000000 : ℚ)⟩, ⟨(1160110001753/10000000000000 : ℚ),(580055000877/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-61051206231351/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (183157891583103/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-283327905195007/1604375000000000 : ℚ), (-41983345360739/892187500000000 : ℚ), (-154999609273879/141000000000000 : ℚ)]
            pairSlope := ![(140175201867393/200546875000000 : ℚ), (295950307853683/892187500000000 : ℚ), (2841062179091/1376953125000 : ℚ)]
            pairLower := ![(71/224 : ℚ), (37/224 : ℚ), (803/1024 : ℚ)]
            pairUpper := ![(813/1408 : ℚ), (43/106 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(359124742537/2000000000000 : ℚ),(897811856343/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1695906403547/5000000000000 : ℚ),(678362561419/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(449498132811/10000000000000 : ℚ),(112374533203/2500000000000 : ℚ)⟩, ⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩, ⟨(2593534883231/5000000000000 : ℚ),(5187069766463/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(28374441249/125000000000 : ℚ),(2269955299921/10000000000000 : ℚ)⟩, ⟨(875062340623/10000000000000 : ℚ),(54691396289/625000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-24351882549887/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (72284258332077/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1120996529141143/6417500000000000 : ℚ), (-12998508384483/285500000000000 : ℚ), (-791495607964109/705000000000000 : ℚ)]
            pairSlope := ![(137373238310693/200546875000000 : ℚ), (28410117210769/89218750000000 : ℚ), (14355736987/6884765625 : ℚ)]
            pairLower := ![(71/224 : ℚ), (37/224 : ℚ), (803/1024 : ℚ)]
            pairUpper := ![(813/1408 : ℚ), (43/106 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1739420182133/10000000000000 : ℚ),(869710091067/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3285648106003/10000000000000 : ℚ),(821412026501/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(424402964231/10000000000000 : ℚ),(53050370529/1250000000000 : ℚ)⟩, ⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(5124398185701/10000000000000 : ℚ),(2562199092851/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6901471857/31250000000 : ℚ),(2208470994241/10000000000000 : ℚ)⟩, ⟨(836463747627/10000000000000 : ℚ),(209115936907/2500000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-79872707834969/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (216923214753783/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-715637628721521/2765000000000000 : ℚ), (-41983345360739/892187500000000 : ℚ), (-30269500667/20751953125 : ℚ)]
            pairSlope := ![(75514358423361/86406250000000 : ℚ), (295950307853683/892187500000000 : ℚ), (51021453792/20751953125 : ℚ)]
            pairLower := ![(73/192 : ℚ), (37/224 : ℚ), (1827/2048 : ℚ)]
            pairUpper := ![(113/176 : ℚ), (43/106 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1174598644631/5000000000000 : ℚ),(2349197289263/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2008548284757/5000000000000 : ℚ),(803419313903/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(91826581719/1250000000000 : ℚ),(734612653753/10000000000000 : ℚ)⟩, ⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩, ⟨(1469376880563/2000000000000 : ℚ),(57397534397/78125000000 : ℚ)⟩]
            upperPowers := ![⟨(3022926545369/10000000000000 : ℚ),(302292654537/1000000000000 : ℚ)⟩, ⟨(875062340623/10000000000000 : ℚ),(54691396289/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-32018271850023/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (86037010938703/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1425106825091273/5530000000000000 : ℚ), (-12998508384483/285500000000000 : ℚ), (-403960244232/269775390625 : ℚ)]
            pairSlope := ![(7447284092853/8640625000000 : ℚ), (28410117210769/89218750000000 : ℚ), (673735634857/269775390625 : ℚ)]
            pairLower := ![(73/192 : ℚ), (37/224 : ℚ), (1827/2048 : ℚ)]
            pairUpper := ![(113/176 : ℚ), (43/106 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2287019417857/10000000000000 : ℚ),(1143509708929/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1955386612243/5000000000000 : ℚ),(3910773224487/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(174984465417/2500000000000 : ℚ),(699937861669/10000000000000 : ℚ)⟩, ⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(7305057460571/10000000000000 : ℚ),(1826264365143/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1478345308539/5000000000000 : ℚ),(2956690617079/10000000000000 : ℚ)⟩, ⟨(836463747627/10000000000000 : ℚ),(209115936907/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,1/2,-1/4,1/2] : Fin 4 → ℝ) i) ((![1/2,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/4,1/2,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,1,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/4,1/2,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,1,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart030
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![15/16,0,-5/8,1/2] : Fin 4 → ℝ) i) ((![1,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![1/4,1/2,-1/4,1/2] : Fin 4 → ℝ) i) ((![1/2,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart015.checkedPacket, HlawkaHalfFarEta12CoverPart030.checkedPacket⟩

#print axioms solution
