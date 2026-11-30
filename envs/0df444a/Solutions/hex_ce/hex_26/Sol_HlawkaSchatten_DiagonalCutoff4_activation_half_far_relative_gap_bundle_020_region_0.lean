-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_020_region_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:40:00.943128+00:00
-- url     : https://prove2.me/submissions/1d8b55eb-6365-4f2f-9386-b85bcf958be6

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
namespace HlawkaHalfFarEta12CoverPart025
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 1 (1/2 : ℚ)) 2 (1/8 : ℚ)) 1 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 3 (1/2 : ℚ)) 0 (1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.split 0 (1/8 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-10455423448063/200000000000000 : ℚ), (-17/10 : ℚ), (-1369358566433/8000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (60298612326081/200000000000000 : ℚ), (27/10 : ℚ), (127244593939041/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2585770545503/83125000000000 : ℚ), (-572513549179111/1070000000000000 : ℚ), (-3063829576763817/15805000000000000 : ℚ)]
            pairSlope := ![(722183229561/2597656250000 : ℚ), (22301667919947/16718750000000 : ℚ), (23017924844431/30869140625000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (43/78 : ℚ), (57/176 : ℚ)]
            pairUpper := ![(197/512 : ℚ), (49/64 : ℚ), (619/1024 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(307512454353/10000000000000 : ℚ),(153756227177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503440649423/5000000000000 : ℚ),(1006881298847/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1116640969001/10000000000000 : ℚ),(558320484501/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2356381369241/10000000000000 : ℚ),(1178190684621/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(476406751133/10000000000000 : ℚ),(238203375567/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(94828728849/1250000000000 : ℚ),(758629830793/10000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩, ⟨(1284472686677/5000000000000 : ℚ),(513789074671/2000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-4036344284697/80000000000000 : ℚ), (-7/4 : ℚ), (-13509614142889/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (23032108420739/80000000000000 : ℚ), (11/4 : ℚ), (49682666409409/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-39817176469519/1330000000000000 : ℚ), (-721530354698603/1337500000000000 : ℚ), (-1518135004573033/7902500000000000 : ℚ)]
            pairSlope := ![(690404626983/2597656250000 : ℚ), (111284839489473/83593750000000 : ℚ), (22602825575363/30869140625000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (43/78 : ℚ), (57/176 : ℚ)]
            pairUpper := ![(197/512 : ℚ), (49/64 : ℚ), (619/1024 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1126212133/39062500000 : ℚ),(288310306049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120621554847/1250000000000 : ℚ),(964972438777/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(261728504781/2500000000000 : ℚ),(8375312153/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2258303018609/10000000000000 : ℚ),(225830301861/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(450293851131/10000000000000 : ℚ),(112573462783/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(723252143203/10000000000000 : ℚ),(180813035801/2500000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩, ⟨(626274044041/2500000000000 : ℚ),(501019235233/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-50130670547113/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (161783852379471/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3816641391781/47968750000000 : ℚ), (-1902795509980331/3032500000000000 : ℚ), (-20075348386396569/71990000000000000 : ℚ)]
            pairSlope := ![(52672125537/119921875000 : ℚ), (22224538818963/15162500000000 : ℚ), (1601110107762/1757568359375 : ℚ)]
            pairLower := ![(7/32 : ℚ), (187/312 : ℚ), (279/704 : ℚ)]
            pairUpper := ![(587/1280 : ℚ), (127/160 : ℚ), (1669/2560 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(737215743339/5000000000000 : ℚ),(1474431486679/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1497998633143/5000000000000 : ℚ),(2995997266287/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2510469409551/10000000000000 : ℚ),(156904338097/625000000000 : ℚ)⟩, ⟨(102705850231/1250000000000 : ℚ),(821646801849/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1218585357427/10000000000000 : ℚ),(304646339357/2500000000000 : ℚ)⟩, ⟨(669971157267/1250000000000 : ℚ),(5359769258137/10000000000000 : ℚ)⟩, ⟨(78763355783/250000000000 : ℚ),(3150534231321/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-19923094347573/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (63616277493659/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-47662906069131/614000000000000 : ℚ), (-7695216820704029/12130000000000000 : ℚ), (-5003369219053639/17997500000000000 : ℚ)]
            pairSlope := ![(509470462867/1199218750000 : ℚ), (5559827563329/3790625000000 : ℚ), (25293111921209/28121093750000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (187/312 : ℚ), (279/704 : ℚ)]
            pairUpper := ![(587/1280 : ℚ), (127/160 : ℚ), (1669/2560 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(711539083841/5000000000000 : ℚ),(1423078167683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(361456122123/1250000000000 : ℚ),(578329795397/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1223514973783/5000000000000 : ℚ),(2447029947567/10000000000000 : ℚ)⟩, ⟨(156897759543/2000000000000 : ℚ),(196122199429/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(146499915741/1250000000000 : ℚ),(1171999325929/10000000000000 : ℚ)⟩, ⟨(2649111784893/5000000000000 : ℚ),(5298223569787/10000000000000 : ℚ)⟩, ⟨(1541931304367/5000000000000 : ℚ),(616772521747/2000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-37427531801947/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (134594530518573/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-78884366036441/2053750000000000 : ℚ), (-3818587585709/10000000000000 : ℚ), (-38975075264197/172500000000000 : ℚ)]
          pairSlope := ![(86369586764463/256718750000000 : ℚ), (58665235258489/53750000000000 : ℚ), (134706173539/161718750000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (43/92 : ℚ), (213/640 : ℚ)]
          pairUpper := ![(2291/5184 : ℚ), (129/184 : ℚ), (21/32 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1100809758879/10000000000000 : ℚ),(6880060993/62500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2492491305899/10000000000000 : ℚ),(24924913059/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(512789353167/10000000000000 : ℚ),(32049334573/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(551368897927/5000000000000 : ℚ),(220547559171/2000000000000 : ℚ)⟩, ⟨(3833399621919/10000000000000 : ℚ),(23958747637/62500000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-14794293749673/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (52639319212249/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-610732369253153/16430000000000000 : ℚ), (-1913626794699/5000000000000 : ℚ), (-154997579482231/690000000000000 : ℚ)]
          pairSlope := ![(20771901200133/64179687500000 : ℚ), (7276804653023/6718750000000 : ℚ), (2654736094817/3234375000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (43/92 : ℚ), (213/640 : ℚ)]
          pairUpper := ![(2291/5184 : ℚ), (129/184 : ℚ), (21/32 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132091908479/1250000000000 : ℚ),(1056735267833/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2392696327829/10000000000000 : ℚ),(239269632783/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(485343235503/10000000000000 : ℚ),(30333952219/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(66163775937/625000000000 : ℚ),(1058620414993/10000000000000 : ℚ)⟩, ⟨(30127470997/80000000000 : ℚ),(1882966937313/5000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (1/8 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-10455423448063/200000000000000 : ℚ), (-17/10 : ℚ), (-4742184638947/40000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (60298612326081/200000000000000 : ℚ), (27/10 : ℚ), (100973618244603/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14518415829257/461875000000000 : ℚ), (-60348361627113/162500000000000 : ℚ), (-8356357577035987/69590000000000000 : ℚ)]
            pairSlope := ![(810089661183/2886718750000 : ℚ), (2742042786037/2539062500000 : ℚ), (19796147085121/33979492187500 : ℚ)]
            pairLower := ![(1/8 : ℚ), (29/64 : ℚ), (43/176 : ℚ)]
            pairUpper := ![(1091/2816 : ℚ), (181/256 : ℚ), (1133/2048 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(307512454353/10000000000000 : ℚ),(153756227177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(697380093961/10000000000000 : ℚ),(348690046981/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1116640969001/10000000000000 : ℚ),(558320484501/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116867613709/625000000000 : ℚ),(373976363869/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(111288587761/5000000000000 : ℚ),(222577175523/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(772891747761/10000000000000 : ℚ),(386445873881/5000000000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(2022226910533/10000000000000 : ℚ),(1011113455267/5000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-4036344284697/80000000000000 : ℚ), (-7/4 : ℚ), (-9293522436741/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (23032108420739/80000000000000 : ℚ), (11/4 : ℚ), (39157919500249/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-223623673484073/7390000000000000 : ℚ), (-120931075318939/325000000000000 : ℚ), (-8220469155044101/69590000000000000 : ℚ)]
            pairSlope := ![(3873406062053/14433593750000 : ℚ), (2720429838863/2539062500000 : ℚ), (4828487018036/8494873046875 : ℚ)]
            pairLower := ![(1/8 : ℚ), (29/64 : ℚ), (43/176 : ℚ)]
            pairUpper := ![(1091/2816 : ℚ), (181/256 : ℚ), (1133/2048 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1126212133/39062500000 : ℚ),(288310306049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(331911515597/5000000000000 : ℚ),(132764606239/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(261728504781/2500000000000 : ℚ),(8375312153/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1779905431829/10000000000000 : ℚ),(177990543183/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(51858317821/2500000000000 : ℚ),(41486654257/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(368551581933/5000000000000 : ℚ),(737103163867/10000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(490811683097/2500000000000 : ℚ),(1963246732389/10000000000000 : ℚ)⟩] }
        )
        (.split 1 (15/16 : ℚ)
          (.cell
            { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-40799525564979/200000000000000 : ℚ)]
              slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (142107110559081/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-14377847654831/180000000000000 : ℚ), (-2165321551475811/4142500000000000 : ℚ), (-10318381869009823/46190000000000000 : ℚ)]
              pairSlope := ![(495726254149/1125000000000 : ℚ), (84575940286683/64726562500000 : ℚ), (3590114106623/4510742187500 : ℚ)]
              pairLower := ![(7/32 : ℚ), (159/284 : ℚ), (127/352 : ℚ)]
              pairUpper := ![(103/224 : ℚ), (95/128 : ℚ), (3107/5120 : ℚ)]
              anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1199986046027/10000000000000 : ℚ),(299996511507/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2631613158501/10000000000000 : ℚ),(1315806579251/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2088395349971/10000000000000 : ℚ),(522098837493/2500000000000 : ℚ)⟩, ⟨(318841511681/5000000000000 : ℚ),(637683023363/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(306853347823/2500000000000 : ℚ),(1227413391293/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩, ⟨(32449088519/125000000000 : ℚ),(2595927081521/10000000000000 : ℚ)⟩] }
            { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-16152953353443/80000000000000 : ℚ)]
              slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (55666310463357/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-2630420064301/33750000000000 : ℚ), (-4363685536406973/8285000000000000 : ℚ), (-2049140817766177/9238000000000000 : ℚ)]
              pairSlope := ![(3596562474239/8437500000000 : ℚ), (10543351645287/8090820312500 : ℚ), (7061646880937/9021484375000 : ℚ)]
              pairLower := ![(7/32 : ℚ), (159/284 : ℚ), (127/352 : ℚ)]
              pairUpper := ![(103/224 : ℚ), (95/128 : ℚ), (3107/5120 : ℚ)]
              anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1153782382387/10000000000000 : ℚ),(288445595597/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2530286839243/10000000000000 : ℚ),(632571709811/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(2028694523189/10000000000000 : ℚ),(202869452319/1000000000000 : ℚ)⟩, ⟨(37874588709/625000000000 : ℚ),(121198683869/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩, ⟨(506379422829/2000000000000 : ℚ),(1265948557073/5000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-7047289095819/40000000000000 : ℚ)]
              slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (5183124920793/8000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-388278692589/4843750000000 : ℚ), (-375641667343169/867500000000000 : ℚ), (-54140680962996869/291730000000000000 : ℚ)]
              pairSlope := ![(133791359701/302734375000 : ℚ), (7904752667329/6777343750000 : ℚ), (81904479019/113957031250 : ℚ)]
              pairLower := ![(7/32 : ℚ), (131/256 : ℚ), (229/704 : ℚ)]
              pairUpper := ![(59/128 : ℚ), (79/112 : ℚ), (5983/10240 : ℚ)]
              anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1036366043501/10000000000000 : ℚ),(518183021751/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2399594870737/10000000000000 : ℚ),(1199797435369/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(241034732023/5000000000000 : ℚ),(482069464047/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(3896767417619/10000000000000 : ℚ),(194838370881/500000000000 : ℚ)⟩, ⟨(292941862037/1250000000000 : ℚ),(2343534896297/10000000000000 : ℚ)⟩] }
            { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-2782530726183/16000000000000 : ℚ)]
              slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (50620842414351/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-4849762664731/62000000000000 : ℚ), (-754481788631257/1735000000000000 : ℚ), (-10719334486119639/58346000000000000 : ℚ)]
              pairSlope := ![(41419462471/96875000000 : ℚ), (7857687318817/6777343750000 : ℚ), (20082249483747/28489257812500 : ℚ)]
              pairLower := ![(7/32 : ℚ), (131/256 : ℚ), (229/704 : ℚ)]
              pairUpper := ![(59/128 : ℚ), (79/112 : ℚ), (5983/10240 : ℚ)]
              anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198752194727/2000000000000 : ℚ),(248440243409/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(230094738247/1000000000000 : ℚ),(2300947382471/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(56968236643/1250000000000 : ℚ),(91149178629/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩, ⟨(2281404937121/10000000000000 : ℚ),(1140702468561/5000000000000 : ℚ)⟩] }
          )
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-10455423448063/200000000000000 : ℚ), (-17/10 : ℚ), (-21722516006597/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (60298612326081/200000000000000 : ℚ), (27/10 : ℚ), (19111195270431/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12609371869503/430625000000000 : ℚ), (-397283617181667/1652500000000000 : ℚ), (-2466471780917/19000000000000 : ℚ)]
            pairSlope := ![(886178352191/3364257812500 : ℚ), (33875303526519/41312500000000 : ℚ), (368434108919/608593750000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (31/80 : ℚ), (41/160 : ℚ)]
            pairUpper := ![(1041/2816 : ℚ), (187/312 : ℚ), (287/512 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(307512454353/10000000000000 : ℚ),(153756227177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159724382401/2500000000000 : ℚ),(127779505921/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1116640969001/10000000000000 : ℚ),(558320484501/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27649298713/156250000000 : ℚ),(1769555117633/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(773274356909/10000000000000 : ℚ),(77327435691/1000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(680939948279/10000000000000 : ℚ),(17023498707/250000000000 : ℚ)⟩, ⟨(2510469409551/10000000000000 : ℚ),(156904338097/625000000000 : ℚ)⟩, ⟨(523832253311/2500000000000 : ℚ),(419065802649/2000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-4036344284697/80000000000000 : ℚ), (-7/4 : ℚ), (-8500365505727/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (23032108420739/80000000000000 : ℚ), (11/4 : ℚ), (36996882562563/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-193862196729587/6890000000000000 : ℚ), (-1579381301896523/6610000000000000 : ℚ), (-151821770697/1187500000000 : ℚ)]
            pairSlope := ![(6765441731433/26914062500000 : ℚ), (66672650156307/82625000000000 : ℚ), (1799057905889/3042968750000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (31/80 : ℚ), (41/160 : ℚ)]
            pairUpper := ![(1041/2816 : ℚ), (187/312 : ℚ), (287/512 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1126212133/39062500000 : ℚ),(288310306049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607168964693/10000000000000 : ℚ),(303584482347/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(261728504781/2500000000000 : ℚ),(8375312153/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(420419120029/2500000000000 : ℚ),(1681676480117/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(737474815353/10000000000000 : ℚ),(368737407677/5000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(647887673623/10000000000000 : ℚ),(80985959203/1250000000000 : ℚ)⟩, ⟨(1223514973783/5000000000000 : ℚ),(2447029947567/10000000000000 : ℚ)⟩, ⟨(127222182219/625000000000 : ℚ),(407110983101/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-35566006638479/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (130339870663293/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2763057980787/36250000000000 : ℚ), (-318103168141343/970000000000000 : ℚ), (-36786135881599/177500000000000 : ℚ)]
            pairSlope := ![(480242971433/1132812500000 : ℚ), (2983024620303/3031250000000 : ℚ), (2145151062777/2773437500000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (29/64 : ℚ), (43/128 : ℚ)]
            pairUpper := ![(57/128 : ℚ), (101/156 : ℚ), (157/256 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1046059018777/10000000000000 : ℚ),(523029509389/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2413701308579/10000000000000 : ℚ),(120685065429/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1125628789553/10000000000000 : ℚ),(562814394777/5000000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(1335522347391/5000000000000 : ℚ),(2671044694783/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-14045197708399/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (50927204771663/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-21543862335029/290000000000000 : ℚ), (-1589305946392969/4850000000000000 : ℚ), (-145979640289673/710000000000000 : ℚ)]
            pairSlope := ![(927948426453/2265625000000 : ℚ), (73768236705891/75781250000000 : ℚ), (2108559693291/2773437500000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (29/64 : ℚ), (43/128 : ℚ)]
            pairUpper := ![(57/128 : ℚ), (101/156 : ℚ), (157/256 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1003228407741/10000000000000 : ℚ),(501614203871/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1157436472083/5000000000000 : ℚ),(2314872944167/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1081006826647/10000000000000 : ℚ),(135125853331/1250000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(2606538472633/10000000000000 : ℚ),(1303269236317/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.split 3 (3/8 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-42488417571961/200000000000000 : ℚ), (-17/10 : ℚ), (-67250613196399/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (145783044059103/200000000000000 : ℚ), (27/10 : ℚ), (194657588552223/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10679049472714867/77990000000000000 : ℚ), (-8516097245538557/15130000000000000 : ℚ), (-3392573870577497/8150000000000000 : ℚ)]
            pairSlope := ![(3650810889423/6092968750000 : ℚ), (65454441468897/47281250000000 : ℚ), (9112403544981/7958984375000 : ℚ)]
            pairLower := ![(337/1184 : ℚ), (43/78 : ℚ), (347/704 : ℚ)]
            pairUpper := ![(1361/2560 : ℚ), (127/160 : ℚ), (727/1024 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(24993186807/200000000000 : ℚ),(1249659340351/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1977959211657/10000000000000 : ℚ),(988979605829/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1349843000547/5000000000000 : ℚ),(539937200219/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1802385079187/5000000000000 : ℚ),(28838161267/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(168081974133/5000000000000 : ℚ),(336163948267/10000000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(185077410839/1250000000000 : ℚ),(1480619286713/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1816222416951/10000000000000 : ℚ),(227027802119/1250000000000 : ℚ)⟩, ⟨(669971157267/1250000000000 : ℚ),(5359769258137/10000000000000 : ℚ)⟩, ⟨(158632810141/400000000000 : ℚ),(1982910126763/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-16834243102961/80000000000000 : ℚ), (-7/4 : ℚ), (-5374553007437/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (57149160431451/80000000000000 : ℚ), (11/4 : ℚ), (15392077565733/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1433881418051729/10635000000000000 : ℚ), (-2148860642364641/3782500000000000 : ℚ), (-5107665090308909/12225000000000000 : ℚ)]
            pairSlope := ![(2428634156149/4154296875000 : ℚ), (26160086347317/18912500000000 : ℚ), (13581225212027/11938476562500 : ℚ)]
            pairLower := ![(337/1184 : ℚ), (43/78 : ℚ), (347/704 : ℚ)]
            pairUpper := ![(1361/2560 : ℚ), (127/160 : ℚ), (727/1024 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(300611483981/2500000000000 : ℚ),(48097837437/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(95974160847/500000000000 : ℚ),(1919483216941/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(64942227763/250000000000 : ℚ),(2597689110521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3498199446757/10000000000000 : ℚ),(1749099723379/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(63138613613/2000000000000 : ℚ),(157846534033/5000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(1429161285277/10000000000000 : ℚ),(714580642639/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1759745809559/10000000000000 : ℚ),(43993645239/250000000000 : ℚ)⟩, ⟨(2649111784893/5000000000000 : ℚ),(5298223569787/10000000000000 : ℚ)⟩, ⟨(3898474960191/10000000000000 : ℚ),(60913671253/156250000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-71241186450357/200000000000000 : ℚ), (-17/10 : ℚ), (-88732094266307/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (201852461875203/200000000000000 : ℚ), (27/10 : ℚ), (231776273819223/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12807002578674861/56890000000000000 : ℚ), (-8516097245538557/15130000000000000 : ℚ), (-15313214060016467/26830000000000000 : ℚ)]
            pairSlope := ![(14178028853629/17778125000000 : ℚ), (65454441468897/47281250000000 : ℚ), (28959230679797/20960937500000 : ℚ)]
            pairLower := ![(863/2368 : ℚ), (43/78 : ℚ), (813/1408 : ℚ)]
            pairUpper := ![(387/640 : ℚ), (127/160 : ℚ), (983/1280 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(523832253311/2500000000000 : ℚ),(419065802649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2609767478419/10000000000000 : ℚ),(130488373921/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(934502138311/2500000000000 : ℚ),(747601710649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2146076609437/5000000000000 : ℚ),(34337225751/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(655237227/10000000000 : ℚ),(655237227001/10000000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(28374441249/125000000000 : ℚ),(2269955299921/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(514237414417/2000000000000 : ℚ),(1285593536043/5000000000000 : ℚ)⟩, ⟨(669971157267/1250000000000 : ℚ),(5359769258137/10000000000000 : ℚ)⟩, ⟨(4902612634447/10000000000000 : ℚ),(306413289653/625000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-28497768817081/80000000000000 : ℚ), (-7/4 : ℚ), (-35639055051457/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (79890211039199/80000000000000 : ℚ), (11/4 : ℚ), (92107337275789/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12717622442625599/56890000000000000 : ℚ), (-2148860642364641/3782500000000000 : ℚ), (-15455360034956507/26830000000000000 : ℚ)]
            pairSlope := ![(69720364459423/88890625000000 : ℚ), (26160086347317/18912500000000 : ℚ), (28928359758617/20960937500000 : ℚ)]
            pairLower := ![(863/2368 : ℚ), (43/78 : ℚ), (813/1408 : ℚ)]
            pairUpper := ![(387/640 : ℚ), (127/160 : ℚ), (983/1280 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(127222182219/625000000000 : ℚ),(407110983101/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(636411697347/2500000000000 : ℚ),(2545646789389/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1815686614527/5000000000000 : ℚ),(726274645811/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4186697148899/10000000000000 : ℚ),(41866971489/100000000000 : ℚ)⟩]
            lowerPowers := ![⟨(311494241869/5000000000000 : ℚ),(622988483739/10000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(6901471857/31250000000 : ℚ),(2208470994241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2507322658317/10000000000000 : ℚ),(1253661329159/5000000000000 : ℚ)⟩, ⟨(2649111784893/5000000000000 : ℚ),(5298223569787/10000000000000 : ℚ)⟩, ⟨(4838321881387/10000000000000 : ℚ),(1209580470347/2500000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (3/8 : ℚ)
        (.split 2 (7/32 : ℚ)
          (.cell
            { offset := ![(-2927879758319/200000000000000 : ℚ), (-34966585525387/200000000000000 : ℚ), (-17/10 : ℚ), (-46581029063271/200000000000000 : ℚ)]
              slope := ![(27055487819853/200000000000000 : ℚ), (25790480368281/40000000000000 : ℚ), (27/10 : ℚ), (154473323756589/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-48979993504253981/415205000000000000 : ℚ), (-60348361627113/162500000000000 : ℚ), (-25954726383634059/87610000000000000 : ℚ)]
              pairSlope := ![(85778756641413/162189453125000 : ℚ), (2742042786037/2539062500000 : ℚ), (19785891743629/21389160156250 : ℚ)]
              pairLower := ![(751/2592 : ℚ), (29/64 : ℚ), (305/704 : ℚ)]
              pairUpper := ![(2657/5632 : ℚ), (181/256 : ℚ), (2571/4096 : ℚ)]
              anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1028428986039/10000000000000 : ℚ),(25710724651/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274006053313/2000000000000 : ℚ),(685015133283/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2388007441507/10000000000000 : ℚ),(597001860377/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2860617106603/10000000000000 : ℚ),(715154276651/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(352706397797/10000000000000 : ℚ),(176353198899/5000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(52255666443/500000000000 : ℚ),(1045113328861/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1315430939227/10000000000000 : ℚ),(328857734807/2500000000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(2843830760099/10000000000000 : ℚ),(28438307601/100000000000 : ℚ)⟩] }
            { offset := ![(-1103984539389/80000000000000 : ℚ), (-2760827496201/16000000000000 : ℚ), (-7/4 : ℚ), (-18487224658529/80000000000000 : ℚ)]
              slope := ![(10093572931409/80000000000000 : ℚ), (50369227271077/80000000000000 : ℚ), (11/4 : ℚ), (60659095999139/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-13729870176039221/118630000000000000 : ℚ), (-120931075318939/325000000000000 : ℚ), (-5177540217648043/17522000000000000 : ℚ)]
              pairSlope := ![(119064653077491/231699218750000 : ℚ), (2720429838863/2539062500000 : ℚ), (9768386615757/10694580078125 : ℚ)]
              pairLower := ![(751/2592 : ℚ), (29/64 : ℚ), (305/704 : ℚ)]
              pairUpper := ![(2657/5632 : ℚ), (181/256 : ℚ), (2571/4096 : ℚ)]
              anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(98600982007/1000000000000 : ℚ),(986009820071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(330129011759/2500000000000 : ℚ),(1320516047037/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(2289510330503/10000000000000 : ℚ),(286188791313/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(689307909081/2500000000000 : ℚ),(110289265453/400000000000 : ℚ)⟩]
              lowerPowers := ![⟨(82880734871/2500000000000 : ℚ),(66304587897/2000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(62644040679/625000000000 : ℚ),(200460930173/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1266935477691/10000000000000 : ℚ),(316733869423/2500000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1389187472319/5000000000000 : ℚ),(2778374944639/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-9484295462421/200000000000000 : ℚ), (-50955436273909/200000000000000 : ℚ), (-17/10 : ℚ), (-63739872811231/200000000000000 : ℚ)]
              slope := ![(11341773397233/40000000000000 : ℚ), (32690936352231/40000000000000 : ℚ), (27/10 : ℚ), (188195995328211/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1669676539185889/8777500000000000 : ℚ), (-137203129029259/295000000000000 : ℚ), (-15543951225752499/40190000000000000 : ℚ)]
              pairSlope := ![(96131079803241/137148437500000 : ℚ), (354068693449/288085937500 : ℚ), (4256341689391/3924804687500 : ℚ)]
              pairLower := ![(3793/10368 : ℚ), (131/256 : ℚ), (1391/2816 : ℚ)]
              pairUpper := ![(137/256 : ℚ), (95/128 : ℚ), (1377/2048 : ℚ)]
              anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(374672325543/2500000000000 : ℚ),(1498689302173/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(374940428301/2000000000000 : ℚ),(937351070753/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(756734637783/2500000000000 : ℚ),(3026938551133/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(871277756149/2500000000000 : ℚ),(3485111024597/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(662029293089/10000000000000 : ℚ),(66202929309/1000000000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(744637835219/5000000000000 : ℚ),(1489275670439/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩, ⟨(3423976438343/10000000000000 : ℚ),(427997054793/1250000000000 : ℚ)⟩] }
            { offset := ![(-3654833870601/80000000000000 : ℚ), (-20256996034811/80000000000000 : ℚ), (-7/4 : ℚ), (-25444627306851/80000000000000 : ℚ)]
              slope := ![(21621874326833/80000000000000 : ℚ), (64292703109569/80000000000000 : ℚ), (11/4 : ℚ), (74331873923241/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-6607300957330347/35110000000000000 : ℚ), (-137997239436901/295000000000000 : ℚ), (-1557680528753859/4019000000000000 : ℚ)]
              pairSlope := ![(235379125773/342871093750 : ℚ), (1410182850661/1152343750000 : ℚ), (1055458753679/981201171875 : ℚ)]
              pairLower := ![(3793/10368 : ℚ), (131/256 : ℚ), (1391/2816 : ℚ)]
              pairUpper := ![(137/256 : ℚ), (95/128 : ℚ), (1377/2048 : ℚ)]
              anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(1446928288199/10000000000000 : ℚ),(7234641441/50000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1817473379059/10000000000000 : ℚ),(90873668953/500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(2922395595889/10000000000000 : ℚ),(292239559589/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(675744308393/2000000000000 : ℚ),(1689360770983/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(314783241561/5000000000000 : ℚ),(629566483123/10000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1437672013749/10000000000000 : ℚ),(1150137611/8000000000 : ℚ)⟩]
              upperPowers := ![⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩, ⟨(3356687929529/10000000000000 : ℚ),(335668792953/1000000000000 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-71241186450357/200000000000000 : ℚ), (-17/10 : ℚ), (-15267272117431/40000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (201852461875203/200000000000000 : ℚ), (27/10 : ℚ), (210825497023227/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47913066548007/205000000000000 : ℚ), (-36807857699731/92500000000000 : ℚ), (-1183932526078983/2466250000000000 : ℚ)]
            pairSlope := ![(652133990871/800781250000 : ℚ), (1645534896391/1445312500000 : ℚ), (1922199395039/1541406250000 : ℚ)]
            pairLower := ![(643/1728 : ℚ), (29/64 : ℚ), (743/1408 : ℚ)]
            pairUpper := ![(39/64 : ℚ), (95/128 : ℚ), (1889/2560 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(523832253311/2500000000000 : ℚ),(419065802649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2245187076091/10000000000000 : ℚ),(561296769023/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(934502138311/2500000000000 : ℚ),(747601710649/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9760439677/25000000000 : ℚ),(3904175870801/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(693108993177/10000000000000 : ℚ),(346554496589/5000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1780092740931/10000000000000 : ℚ),(445023185233/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩, ⟨(2200636867083/5000000000000 : ℚ),(4401273734167/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-28497768817081/80000000000000 : ℚ), (-7/4 : ℚ), (-30575018419719/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (79890211039199/80000000000000 : ℚ), (11/4 : ℚ), (83548414344439/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-476082631693429/2050000000000000 : ℚ), (-73871844614873/185000000000000 : ℚ), (-2382618237952719/4932500000000000 : ℚ)]
            pairSlope := ![(12834815804343/16015625000000 : ℚ), (8176740779/7226562500 : ℚ), (191458008643/154140625000 : ℚ)]
            pairLower := ![(643/1728 : ℚ), (29/64 : ℚ), (743/1408 : ℚ)]
            pairUpper := ![(39/64 : ℚ), (95/128 : ℚ), (1889/2560 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(127222182219/625000000000 : ℚ),(407110983101/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2183929887121/10000000000000 : ℚ),(1091964943561/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1815686614527/5000000000000 : ℚ),(726274645811/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1898827598737/5000000000000 : ℚ),(151906207899/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(164920599307/2500000000000 : ℚ),(659682397229/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1724097956587/10000000000000 : ℚ),(431024489147/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩, ⟨(4334888983537/10000000000000 : ℚ),(2167444491769/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-66887674378319/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (193995480969387/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5235214843279437/37947500000000000 : ℚ), (-3818587585709/10000000000000 : ℚ), (-9910114662697983/20830000000000000 : ℚ)]
          pairSlope := ![(2977026119342127/4743437500000000 : ℚ), (58665235258489/53750000000000 : ℚ), (5124687107973/4068359375000 : ℚ)]
          pairLower := ![(5/19 : ℚ), (43/92 : ℚ), (1279/2560 : ℚ)]
          pairUpper := ![(1481/2592 : ℚ), (129/184 : ℚ), (37/48 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1967284540537/10000000000000 : ℚ),(983642270269/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89812722671/250000000000 : ℚ),(3592508906841/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(383921622599/2500000000000 : ℚ),(1535686490397/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2206399577/10000000000 : ℚ),(2206399577001/10000000000000 : ℚ)⟩, ⟨(3833399621919/10000000000000 : ℚ),(23958747637/62500000000 : ℚ)⟩, ⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-26725059520681/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (76690929352477/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5161484545829971/37947500000000000 : ℚ), (-1913626794699/5000000000000 : ℚ), (-9974454919321447/20830000000000000 : ℚ)]
          pairSlope := ![(2910345116818347/4743437500000000 : ℚ), (7276804653023/6718750000000 : ℚ), (10214390206443/8136718750000 : ℚ)]
          pairLower := ![(5/19 : ℚ), (43/92 : ℚ), (1279/2560 : ℚ)]
          pairUpper := ![(1481/2592 : ℚ), (129/184 : ℚ), (37/48 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238616602863/1250000000000 : ℚ),(381786564581/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3485951334203/10000000000000 : ℚ),(871487833551/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(1483317405049/10000000000000 : ℚ),(29666348101/200000000000 : ℚ)⟩]
          upperPowers := ![⟨(536377037549/2500000000000 : ℚ),(2145508150197/10000000000000 : ℚ)⟩, ⟨(30127470997/80000000000 : ℚ),(1882966937313/5000000000000 : ℚ)⟩, ⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-47504176756941/200000000000000 : ℚ), (-17/10 : ℚ), (-9736586581161/40000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (31278768253749/40000000000000 : ℚ), (27/10 : ℚ), (31765230485703/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8988184288294043/72605000000000000 : ℚ), (-397283617181667/1652500000000000 : ℚ), (-1220225258599253/3390000000000000 : ℚ)]
            pairSlope := ![(643739902999941/1134453125000000 : ℚ), (33875303526519/41312500000000 : ℚ), (140868055037/132421875000 : ℚ)]
            pairLower := ![(353/1312 : ℚ), (31/80 : ℚ), (283/640 : ℚ)]
            pairUpper := ![(733/1408 : ℚ), (187/312 : ℚ), (181/256 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(34929541733/250000000000 : ℚ),(1397181669321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(178981370977/1250000000000 : ℚ),(1431850967817/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2896182245717/10000000000000 : ℚ),(1448091122859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(735306261243/2500000000000 : ℚ),(2941225044973/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(57756430601/2000000000000 : ℚ),(144391076503/5000000000000 : ℚ)⟩, ⟨(773274356909/10000000000000 : ℚ),(77327435691/1000000000000 : ℚ)⟩, ⟨(69026755977/625000000000 : ℚ),(1104428095633/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(429035839249/2500000000000 : ℚ),(1716143356997/10000000000000 : ℚ)⟩, ⟨(2510469409551/10000000000000 : ℚ),(156904338097/625000000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-18860459289459/80000000000000 : ℚ), (-7/4 : ℚ), (-19337233043363/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (61435573579039/80000000000000 : ℚ), (11/4 : ℚ), (62419374787803/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17671812848233691/145210000000000000 : ℚ), (-1579381301896523/6610000000000000 : ℚ), (-244408028171393/678000000000000 : ℚ)]
            pairSlope := ![(313580237904967/567226562500000 : ℚ), (66672650156307/82625000000000 : ℚ), (698530363673/662109375000 : ℚ)]
            pairLower := ![(353/1312 : ℚ), (31/80 : ℚ), (283/640 : ℚ)]
            pairUpper := ![(733/1408 : ℚ), (187/312 : ℚ), (181/256 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1347175663531/10000000000000 : ℚ),(336793915883/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1381230931667/10000000000000 : ℚ),(345307732917/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(1396263035887/5000000000000 : ℚ),(111701042871/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(354655538567/1250000000000 : ℚ),(2837244308537/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(67608671489/2500000000000 : ℚ),(270434685957/10000000000000 : ℚ)⟩, ⟨(737474815353/10000000000000 : ℚ),(368737407677/5000000000000 : ℚ)⟩, ⟨(16566768183/156250000000 : ℚ),(1060273163713/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(166103441059/1000000000000 : ℚ),(1661034410591/10000000000000 : ℚ)⟩, ⟨(1223514973783/5000000000000 : ℚ),(2447029947567/10000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-64735931103107/200000000000000 : ℚ), (-17/10 : ℚ), (-66004092472613/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (190042368139449/200000000000000 : ℚ), (27/10 : ℚ), (192377978158347/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1202717683973613/6055000000000000 : ℚ), (-318103168141343/970000000000000 : ℚ), (-279008962700123/615000000000000 : ℚ)]
            pairSlope := ![(8722111527869/11826171875000 : ℚ), (2983024620303/3031250000000 : ℚ), (728900209463/600585937500 : ℚ)]
            pairLower := ![(1823/5248 : ℚ), (29/64 : ℚ), (257/512 : ℚ)]
            pairUpper := ![(37/64 : ℚ), (101/156 : ℚ), (95/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(1903997973619/10000000000000 : ℚ),(95199898681/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(485324209357/2500000000000 : ℚ),(1941296837429/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(3519303113693/10000000000000 : ℚ),(1759651556847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89063878777/250000000000 : ℚ),(3562555151081/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(575626360729/10000000000000 : ℚ),(57562636073/1000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(311043073053/2000000000000 : ℚ),(777607682633/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2277501780801/10000000000000 : ℚ),(1138750890401/5000000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-25849670280501/80000000000000 : ℚ), (-7/4 : ℚ), (-26365529654181/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (75082693666651/80000000000000 : ℚ), (11/4 : ℚ), (76032766812937/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2383158526077767/12110000000000000 : ℚ), (-1589305946392969/4850000000000000 : ℚ), (-280517892319387/615000000000000 : ℚ)]
            pairSlope := ![(17117138801849/23652343750000 : ℚ), (73768236705891/75781250000000 : ℚ), (1451064603749/1201171875000 : ℚ)]
            pairLower := ![(1823/5248 : ℚ), (29/64 : ℚ), (257/512 : ℚ)]
            pairUpper := ![(37/64 : ℚ), (101/156 : ℚ), (95/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(923202510017/5000000000000 : ℚ),(369281004007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(941626059077/5000000000000 : ℚ),(376650423631/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(85321242803/250000000000 : ℚ),(3412849712121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3456034855133/10000000000000 : ℚ),(1728017427567/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(54598450331/1000000000000 : ℚ),(545984503311/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1502531883643/10000000000000 : ℚ),(375632970911/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1107974632233/5000000000000 : ℚ),(2215949264467/10000000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (1/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (1/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/4 : ℚ)

private def cell100LeftUpper : Fin 4 → ℚ := Function.update cell10LeftUpper 1 (7/8 : ℚ)
private def cell100RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (7/8 : ℚ)

private def cell1000Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-70019676311021/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (199666347863301/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-108638084461401/703750000000000 : ℚ), (-15861846257977183/21770000000000000 : ℚ), (-225569089792081/590500000000000 : ℚ)]
        pairSlope := ![(173853635457/274902343750 : ℚ), (109050387190329/68031250000000 : ℚ), (2515922564493/2306640625000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (101/156 : ℚ), (15/32 : ℚ)]
        pairUpper := ![(1363/2560 : ℚ), (263/320 : ℚ), (3581/5120 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51485056111/250000000000 : ℚ),(2059402244441/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3697524960431/10000000000000 : ℚ),(231095310027/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
        upperPowers := ![⟨(1823437593839/10000000000000 : ℚ),(22792969923/125000000000 : ℚ)⟩, ⟨(5888105453871/10000000000000 : ℚ),(368006590867/625000000000 : ℚ)⟩, ⟨(476094084209/1250000000000 : ℚ),(3808752673673/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-5600034678817/16000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (15799934780729/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-17143237581253/112600000000000 : ℚ), (-16079409179961733/21770000000000000 : ℚ), (-4521541762882933/11810000000000000 : ℚ)]
        pairSlope := ![(1358699656951/2199218750000 : ℚ), (13675238567523/8503906250000 : ℚ), (2496505471979/2306640625000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (101/156 : ℚ), (15/32 : ℚ)]
        pairUpper := ![(1363/2560 : ℚ), (263/320 : ℚ), (3581/5120 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(200001238529/1000000000000 : ℚ),(2000012385291/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3590894268347/10000000000000 : ℚ),(897723567087/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1766866347/10000000000 : ℚ),(1766866347001/10000000000000 : ℚ)⟩, ⟨(2915317585233/5000000000000 : ℚ),(5830635170467/10000000000000 : ℚ)⟩, ⟨(748254755677/2000000000000 : ℚ),(1870636889193/5000000000000 : ℚ)⟩] }
    )
    (.split 1 (13/16 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-97980126360029/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (9868226218407/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-313428676822103/1210000000000000 : ℚ), (-193373527678451/220000000000000 : ℚ), (-3381375929262411/6290000000000000 : ℚ)]
          pairSlope := ![(32286712384903/37812500000000 : ℚ), (19719500622127/11000000000000 : ℚ), (26116031736773/19656250000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (49/68 : ℚ), (25/44 : ℚ)]
          pairUpper := ![(23/38 : ℚ), (17/20 : ℚ), (239/320 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180110526397/625000000000 : ℚ),(2881768422353/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2284311624631/5000000000000 : ℚ),(4568623249263/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(4128148882051/10000000000000 : ℚ),(1032037220513/2500000000000 : ℚ)⟩, ⟨(27166007103/125000000000 : ℚ),(2173280568241/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(80556292111/312500000000 : ℚ),(2577801347553/10000000000000 : ℚ)⟩, ⟨(6448090131713/10000000000000 : ℚ),(3224045065857/5000000000000 : ℚ)⟩, ⟨(4547465271583/10000000000000 : ℚ),(142108289737/312500000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-39425825963017/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (98220403282661/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-77970195093929/302500000000000 : ℚ), (-98337428013413/110000000000000 : ℚ), (-681770993581439/1258000000000000 : ℚ)]
          pairSlope := ![(3975941949723/4726562500000 : ℚ), (1984616349417/1100000000000 : ℚ), (5211525441221/3931250000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (49/68 : ℚ), (25/44 : ℚ)]
          pairUpper := ![(23/38 : ℚ), (17/20 : ℚ), (239/320 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352016303241/1250000000000 : ℚ),(2816130425929/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(178582551423/400000000000 : ℚ),(558070473197/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(4061062843891/10000000000000 : ℚ),(1015265710973/2500000000000 : ℚ)⟩, ⟨(4126389337/19531250000 : ℚ),(422542268109/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2513892245691/10000000000000 : ℚ),(628473061423/2500000000000 : ℚ)⟩, ⟨(6395905607911/10000000000000 : ℚ),(799488200989/1250000000000 : ℚ)⟩, ⟨(4481586541099/10000000000000 : ℚ),(44815865411/100000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-3625402001417/8000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (234893660058099/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5192572385883/20000000000000 : ℚ), (-350954835750649/430000000000000 : ℚ), (-2606941362189357/5330000000000000 : ℚ)]
          pairSlope := ![(106916519651/125000000000 : ℚ), (92068102656777/53750000000000 : ℚ), (13073946757487/10410156250000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (217/312 : ℚ), (381/704 : ℚ)]
          pairUpper := ![(97/160 : ℚ), (5/6 : ℚ), (187/256 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1332868382873/5000000000000 : ℚ),(2665736765747/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1087470648417/2500000000000 : ℚ),(4349882593669/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3751663495673/10000000000000 : ℚ),(1875831747837/5000000000000 : ℚ)⟩, ⟨(952842805111/5000000000000 : ℚ),(1905685610223/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2589165010131/10000000000000 : ℚ),(647291252533/2500000000000 : ℚ)⟩, ⟨(764048009577/1250000000000 : ℚ),(6112384076617/10000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-36417680698823/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (93382866793139/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-82674982717063/320000000000000 : ℚ), (-356467803491959/430000000000000 : ℚ), (-1311878952925507/2665000000000000 : ℚ)]
          pairSlope := ![(1685368435527/2000000000000 : ℚ), (92537280761523/53750000000000 : ℚ), (1041905057347/832812500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (217/312 : ℚ), (381/704 : ℚ)]
          pairUpper := ![(97/160 : ℚ), (5/6 : ℚ), (187/256 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2601262907057/10000000000000 : ℚ),(1300631453529/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1061168940831/2500000000000 : ℚ),(169787030533/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(3684165527169/10000000000000 : ℚ),(368416552717/1000000000000 : ℚ)⟩, ⟨(1848071929141/10000000000000 : ℚ),(924035964571/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1262589930141/5000000000000 : ℚ),(2525179860283/10000000000000 : ℚ)⟩, ⟨(3028458157963/5000000000000 : ℚ),(6056916315927/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell100LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1000Data) reserveBounds (by decide +kernel)

private def cell1001LeftUpper : Fin 4 → ℚ := Function.update cell10LeftUpper 2 (13/32 : ℚ)
private def cell1001RightLower : Fin 4 → ℚ := Function.update cell100RightLower 2 (13/32 : ℚ)

private def cell10010Data : CertificateTree :=
  (.split 1 (15/16 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-59825274807461/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (180833498231553/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-19157843582153/123750000000000 : ℚ), (-18774982134048939/29930000000000000 : ℚ), (-294366075971861/913200000000000 : ℚ)]
        pairSlope := ![(76598043424/120849609375 : ℚ), (85269292705387/58457031250000 : ℚ), (547379595887/557373046875 : ℚ)]
        pairLower := ![(5/16 : ℚ), (87/142 : ℚ), (7/16 : ℚ)]
        pairUpper := ![(239/448 : ℚ), (199/256 : ℚ), (6763/10240 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17595669061/100000000000 : ℚ),(1759566906101/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3348768485769/10000000000000 : ℚ),(334876848577/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(665983486841/2500000000000 : ℚ),(532786789473/2000000000000 : ℚ)⟩, ⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1833258447079/10000000000000 : ℚ),(45831461177/250000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(815654941813/2500000000000 : ℚ),(3262619767253/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-23853925245973/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (71340120387811/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-3023329040207/19800000000000 : ℚ), (-9489889421012727/14965000000000000 : ℚ), (-2450987675172857/7610000000000000 : ℚ)]
        pairSlope := ![(1915749543253/3093750000000 : ℚ), (34122839624077/23382812500000 : ℚ), (721998077309/743164062500 : ℚ)]
        pairLower := ![(5/16 : ℚ), (87/142 : ℚ), (7/16 : ℚ)]
        pairUpper := ![(239/448 : ℚ), (199/256 : ℚ), (6763/10240 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(851925901641/5000000000000 : ℚ),(1703851803283/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32427327449/100000000000 : ℚ),(3242732744901/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2599471125041/10000000000000 : ℚ),(1299735562521/5000000000000 : ℚ)⟩, ⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(3195644312309/10000000000000 : ℚ),(319564431231/1000000000000 : ℚ)⟩] }
    )
    (.split 3 (1/8 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-1141253065417/8000000000000 : ℚ), (-17/10 : ℚ), (-45904236742849/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (113452339826727/200000000000000 : ℚ), (27/10 : ℚ), (153056356722819/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-143800704283743/1111250000000000 : ℚ), (-169204780568171/314000000000000 : ℚ), (-336933116915521/1377500000000000 : ℚ)]
          pairSlope := ![(9593716248897/17363281250000 : ℚ), (16310885954391/12265625000000 : ℚ), (286216617344/349755859375 : ℚ)]
          pairLower := ![(5/16 : ℚ), (73/128 : ℚ), (13/32 : ℚ)]
          pairUpper := ![(2649/5632 : ℚ), (167/224 : ℚ), (23803/40960 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(419578332873/5000000000000 : ℚ),(839156665747/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(675062305041/5000000000000 : ℚ),(1350124610083/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(42019385121/200000000000 : ℚ),(2100969256051/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(708594244087/2500000000000 : ℚ),(2834376976349/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(130476453281/1000000000000 : ℚ),(1304764532811/10000000000000 : ℚ)⟩, ⟨(565685224937/1250000000000 : ℚ),(4525481799497/10000000000000 : ℚ)⟩, ⟨(461916756487/2000000000000 : ℚ),(577395945609/2500000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-11221276193131/80000000000000 : ℚ), (-7/4 : ℚ), (-3642735994539/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (44148255340299/80000000000000 : ℚ), (11/4 : ℚ), (60086388917621/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-113015865253339/889000000000000 : ℚ), (-85292248260727/157000000000000 : ℚ), (-334855164992501/1377500000000000 : ℚ)]
          pairSlope := ![(2332841937481/4340820312500 : ℚ), (3254931531999/2453125000000 : ℚ), (108302689604/134521484375 : ℚ)]
          pairLower := ![(5/16 : ℚ), (73/128 : ℚ), (13/32 : ℚ)]
          pairUpper := ![(2649/5632 : ℚ), (167/224 : ℚ), (23803/40960 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(801519728079/10000000000000 : ℚ),(10018996601/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(260195428181/2000000000000 : ℚ),(650488570453/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(15677647493/78125000000 : ℚ),(401347775821/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(546239899251/2000000000000 : ℚ),(42674992129/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1256472849133/10000000000000 : ℚ),(628236424567/5000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩, ⟨(2247746389607/10000000000000 : ℚ),(280968298701/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-46729277131063/200000000000000 : ℚ), (-17/10 : ℚ), (-62019524096457/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (154782682894269/200000000000000 : ℚ), (27/10 : ℚ), (184981645319517/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-29485474144108303/148814000000000000 : ℚ), (-169204780568171/314000000000000 : ℚ), (-11469854583079001/32870000000000000 : ℚ)]
          pairSlope := ![(1039704970116241/1453261718750000 : ℚ), (16310885954391/12265625000000 : ℚ), (813636255794/802490234375 : ℚ)]
          pairLower := ![(8179/21632 : ℚ), (73/128 : ℚ), (123/256 : ℚ)]
          pairUpper := ![(1505/2816 : ℚ), (167/224 : ℚ), (13127/20480 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1374390503853/10000000000000 : ℚ),(687195251927/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(912051824947/5000000000000 : ℚ),(364820729979/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(2866345979523/10000000000000 : ℚ),(716586494881/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(685117204887/2000000000000 : ℚ),(856396506109/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(361825812443/5000000000000 : ℚ),(723651624887/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(460553834171/2500000000000 : ℚ),(368443067337/2000000000000 : ℚ)⟩, ⟨(565685224937/1250000000000 : ℚ),(4525481799497/10000000000000 : ℚ)⟩, ⟨(752308463381/2500000000000 : ℚ),(120369354141/400000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-18547153156921/80000000000000 : ℚ), (-7/4 : ℚ), (-24745331700933/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (60784152795883/80000000000000 : ℚ), (11/4 : ℚ), (14605058011379/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-145940756574286979/744070000000000000 : ℚ), (-85292248260727/157000000000000 : ℚ), (-1433929513262837/4108750000000000 : ℚ)]
          pairSlope := ![(407529215298491/581304687500000 : ℚ), (3254931531999/2453125000000 : ℚ), (805410342396/802490234375 : ℚ)]
          pairLower := ![(8179/21632 : ℚ), (73/128 : ℚ), (123/256 : ℚ)]
          pairUpper := ![(1505/2816 : ℚ), (167/224 : ℚ), (13127/20480 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(82799790879/625000000000 : ℚ),(264959330813/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(883761846461/5000000000000 : ℚ),(1767523692923/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(172682252261/625000000000 : ℚ),(2762916036177/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1659665683111/5000000000000 : ℚ),(3319331366223/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(43081392827/625000000000 : ℚ),(689302285233/10000000000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1785400228477/10000000000000 : ℚ),(892700114239/5000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩, ⟨(2943050509023/10000000000000 : ℚ),(91970328407/312500000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell10010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell100RightLower) (realVector cell1001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10010Data) reserveBounds (by decide +kernel)

private def cell10011Data : CertificateTree :=
  (.split 1 (15/16 : ℚ)
    (.split 0 (1/16 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-84509109377843/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (44953672281129/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-117075998602157/450000000000000 : ℚ), (-28238754903769/35468750000000 : ℚ), (-4305177089781913/9750000000000000 : ℚ)]
          pairSlope := ![(12046809993029/14062500000000 : ℚ), (3729703214061/2216796875000 : ℚ), (11249786272879/9521484375000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (89/127 : ℚ), (181/352 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (13/16 : ℚ), (319/448 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2485562040523/10000000000000 : ℚ),(621390510131/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4162377063067/10000000000000 : ℚ),(1040594265767/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(765795776883/2000000000000 : ℚ),(59827795069/156250000000 : ℚ)⟩, ⟨(207480350873/1250000000000 : ℚ),(331968561397/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(499682591727/1250000000000 : ℚ),(3997460733817/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-33912265434569/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (17848357474101/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-116508885238807/450000000000000 : ℚ), (-1834712855287821/2270000000000000 : ℚ), (-288342835743713/650000000000000 : ℚ)]
          pairSlope := ![(11869261488679/14062500000000 : ℚ), (468323605134/277099609375 : ℚ), (2983245328371/2539062500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (89/127 : ℚ), (181/352 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (13/16 : ℚ), (319/448 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(302788084237/1250000000000 : ℚ),(2422304673897/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4056444880477/10000000000000 : ℚ),(2028222440239/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(235094410139/625000000000 : ℚ),(150460422489/400000000000 : ℚ)⟩, ⟨(160554970951/1000000000000 : ℚ),(1605549709511/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(393015645889/1000000000000 : ℚ),(3930156458891/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-82789759185677/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (221878149607467/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5396665681190233/21030000000000000 : ℚ), (-107920387990377/155000000000000 : ℚ), (-2248838904594509/5030000000000000 : ℚ)]
          pairSlope := ![(557242511098537/657187500000000 : ℚ), (59933208558781/38750000000000 : ℚ), (2338575054823/1964843750000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (189/284 : ℚ), (265/512 : ℚ)]
          pairUpper := ![(1621/2696 : ℚ), (55/71 : ℚ), (457/640 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(304374114653/1250000000000 : ℚ),(97399716689/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102721365559/250000000000 : ℚ),(4108854622361/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3330330640883/10000000000000 : ℚ),(832582660221/2500000000000 : ℚ)⟩, ⟨(1689409628321/10000000000000 : ℚ),(844704814161/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(633009826079/2500000000000 : ℚ),(2532039304317/10000000000000 : ℚ)⟩, ⟨(1003718007381/2000000000000 : ℚ),(2509295018453/5000000000000 : ℚ)⟩, ⟨(503498085393/1250000000000 : ℚ),(805596936629/2000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-33209671852319/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (88060734331009/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-178964128554907/701000000000000 : ℚ), (-341523635997/484375000000 : ℚ), (-451951560972233/1006000000000000 : ℚ)]
          pairSlope := ![(91474965165501/109531250000000 : ℚ), (60055955060651/38750000000000 : ℚ), (2326040573523/1964843750000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (189/284 : ℚ), (265/512 : ℚ)]
          pairUpper := ![(1621/2696 : ℚ), (55/71 : ℚ), (457/640 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2372119418021/10000000000000 : ℚ),(1186059709011/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4002760651409/10000000000000 : ℚ),(400276065141/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(3263206266797/10000000000000 : ℚ),(1631603133399/5000000000000 : ℚ)⟩, ⟨(1634683807269/10000000000000 : ℚ),(163468380727/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2468445819393/10000000000000 : ℚ),(1234222909697/5000000000000 : ℚ)⟩, ⟨(4954923310759/10000000000000 : ℚ),(123873082769/250000000000 : ℚ)⟩, ⟨(495090547599/1250000000000 : ℚ),(3960724380793/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (1/16 : ℚ)
      (.split 3 (1/8 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-48813562826737/200000000000000 : ℚ), (-17/10 : ℚ), (-69008949226697/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (159094351648233/200000000000000 : ℚ), (27/10 : ℚ), (197846768874717/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1829800976249/8000000000000 : ℚ), (-49226452755903/70000000000000 : ℚ), (-793226172996153/2215000000000000 : ℚ)]
            pairSlope := ![(12663007664109/16250000000000 : ℚ), (974183078609/625000000000 : ℚ), (1781608389121/1730468750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (37/56 : ℚ), (343/704 : ℚ)]
            pairUpper := ![(195/352 : ℚ), (11/14 : ℚ), (165/256 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(717846512157/5000000000000 : ℚ),(287138604863/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1014837488627/5000000000000 : ℚ),(405934995451/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(2946191697189/10000000000000 : ℚ),(294619169719/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(732765810647/2000000000000 : ℚ),(915957263309/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(1434986926497/10000000000000 : ℚ),(717493463249/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1014841605317/5000000000000 : ℚ),(405936642127/2000000000000 : ℚ)⟩, ⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(3054630916607/10000000000000 : ℚ),(5966076009/19531250000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-155120659459/640000000000 : ℚ), (-7/4 : ℚ), (-1103542565651/3200000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (62527881052989/80000000000000 : ℚ), (11/4 : ℚ), (78258667286701/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-9079647156849/40000000000000 : ℚ), (-49861254983167/70000000000000 : ℚ), (-198423801990109/553750000000000 : ℚ)]
            pairSlope := ![(12438892855873/16250000000000 : ℚ), (1952850349869/1250000000000 : ℚ), (17643620610033/17304687500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (37/56 : ℚ), (343/704 : ℚ)]
            pairUpper := ![(195/352 : ℚ), (11/14 : ℚ), (165/256 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(55400235521/400000000000 : ℚ),(692502944013/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3152978759/16000000000 : ℚ),(246326465547/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(2842176411499/10000000000000 : ℚ),(5684352823/20000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(711442429879/2000000000000 : ℚ),(889303037349/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(1384312107907/10000000000000 : ℚ),(346078026977/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(985309933099/5000000000000 : ℚ),(1970619866199/10000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(298827761791/1000000000000 : ℚ),(2988277617911/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-69578034038587/200000000000000 : ℚ), (-17/10 : ℚ), (-86855678782031/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (198872478558621/200000000000000 : ℚ), (27/10 : ℚ), (228678024204027/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-209460002219646121/671795000000000000 : ℚ), (-49226452755903/70000000000000 : ℚ), (-379437225230371/811000000000000 : ℚ)]
            pairSlope := ![(2471931346804403/2624199218750000 : ℚ), (974183078609/625000000000 : ℚ), (19198331039393/15839843750000 : ℚ)]
            pairLower := ![(40235/86272 : ℚ), (37/56 : ℚ), (3105/5632 : ℚ)]
            pairUpper := ![(107/176 : ℚ), (11/14 : ℚ), (89/128 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(2046412765839/10000000000000 : ℚ),(25580159573/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(510915757541/2000000000000 : ℚ),(1277289393853/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3682823677011/10000000000000 : ℚ),(920705919253/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2117389113/5000000000 : ℚ),(4234778226001/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1275211370831/10000000000000 : ℚ),(79700710677/625000000000 : ℚ)⟩, ⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(1001721953927/5000000000000 : ℚ),(400688781571/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2608867344289/10000000000000 : ℚ),(260886734429/1000000000000 : ℚ)⟩, ⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(3748746729617/10000000000000 : ℚ),(1874373364809/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-5564061007167/16000000000000 : ℚ), (-7/4 : ℚ), (-34871591522779/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (15735270696629/16000000000000 : ℚ), (11/4 : ℚ), (90840137670249/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-418074799435009141/1343590000000000000 : ℚ), (-49861254983167/70000000000000 : ℚ), (-3814926581553687/8110000000000000 : ℚ)]
            pairSlope := ![(4883082492779403/5248398437500000 : ℚ), (1952850349869/1250000000000 : ℚ), (9551150119753/7919921875000 : ℚ)]
            pairLower := ![(40235/86272 : ℚ), (37/56 : ℚ), (3105/5632 : ℚ)]
            pairUpper := ![(107/176 : ℚ), (11/14 : ℚ), (89/128 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(397432929083/2000000000000 : ℚ),(248395580677/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2490827965911/10000000000000 : ℚ),(311353495739/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3576197885597/10000000000000 : ℚ),(1788098942799/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4129097166829/10000000000000 : ℚ),(412909716683/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(245498520527/2000000000000 : ℚ),(306873150659/2500000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(486168866903/2500000000000 : ℚ),(1944675467613/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(636188128591/2500000000000 : ℚ),(508950502873/2000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(1840624108329/5000000000000 : ℚ),(3681248216659/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/8 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-48813562826737/200000000000000 : ℚ), (-17/10 : ℚ), (-68335639615287/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (159094351648233/200000000000000 : ℚ), (27/10 : ℚ), (196629150999537/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-141929274697/625000000000 : ℚ), (-3974258084526161/6455000000000000 : ℚ), (-1131926032022843/3110000000000000 : ℚ)]
            pairSlope := ![(60564790209/78125000000 : ℚ), (72293239436473/50429687500000 : ℚ), (1263027901093/1214843750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (161/256 : ℚ), (55/112 : ℚ)]
            pairUpper := ![(97/176 : ℚ), (95/127 : ℚ), (1657/2560 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(717846512157/5000000000000 : ℚ),(287138604863/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2009871753389/10000000000000 : ℚ),(200987175339/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(2946191697189/10000000000000 : ℚ),(294619169719/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(728256114813/2000000000000 : ℚ),(1820640287033/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(732926804193/5000000000000 : ℚ),(1465853608387/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2001702259591/10000000000000 : ℚ),(250212782449/1250000000000 : ℚ)⟩, ⟨(4566502373337/10000000000000 : ℚ),(2283251186669/5000000000000 : ℚ)⟩, ⟨(3089746624077/10000000000000 : ℚ),(1544873312039/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-155120659459/640000000000 : ℚ), (-7/4 : ℚ), (-27314426883097/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (62527881052989/80000000000000 : ℚ), (11/4 : ℚ), (77762915552553/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-28729737655747/127500000000000 : ℚ), (-4015610881170833/6455000000000000 : ℚ), (-1699383078900473/4665000000000000 : ℚ)]
            pairSlope := ![(1516820512361/1992187500000 : ℚ), (18070371937289/12607421875000 : ℚ), (3753456518329/3644531250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (161/256 : ℚ), (55/112 : ℚ)]
            pairUpper := ![(97/176 : ℚ), (95/127 : ℚ), (1657/2560 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(55400235521/400000000000 : ℚ),(692502944013/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3810606429/19531250000 : ℚ),(1951030491649/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(2842176411499/10000000000000 : ℚ),(5684352823/20000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3534677979661/10000000000000 : ℚ),(1767338989831/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1414646188437/10000000000000 : ℚ),(707323094219/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1942953615563/10000000000000 : ℚ),(485738403891/2500000000000 : ℚ)⟩, ⟨(4500696025433/10000000000000 : ℚ),(2250348012717/5000000000000 : ℚ)⟩, ⟨(1511635205289/5000000000000 : ℚ),(3023270410579/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-69578034038587/200000000000000 : ℚ), (-17/10 : ℚ), (-85057123055369/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (198872478558621/200000000000000 : ℚ), (27/10 : ℚ), (45136995681411/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-101065838289091867/331635000000000000 : ℚ), (-3974258084526161/6455000000000000 : ℚ), (-289038423763857/610000000000000 : ℚ)]
            pairSlope := ![(300650108858099/323862304687500 : ℚ), (72293239436473/50429687500000 : ℚ), (582081890431/476562500000 : ℚ)]
            pairLower := ![(20027/43264 : ℚ), (161/256 : ℚ), (71/128 : ℚ)]
            pairUpper := ![(53/88 : ℚ), (95/127 : ℚ), (893/1280 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(2046412765839/10000000000000 : ℚ),(25580159573/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1250840044931/5000000000000 : ℚ),(2501680089863/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3682823677011/10000000000000 : ℚ),(920705919253/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2089675725991/5000000000000 : ℚ),(4179351451983/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(49989743301/400000000000 : ℚ),(624871791263/5000000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(509179173943/2500000000000 : ℚ),(2036716695773/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2543557929413/10000000000000 : ℚ),(1271778964707/5000000000000 : ℚ)⟩, ⟨(4566502373337/10000000000000 : ℚ),(2283251186669/5000000000000 : ℚ)⟩, ⟨(756592473413/2000000000000 : ℚ),(1891481183533/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-5564061007167/16000000000000 : ℚ), (-7/4 : ℚ), (-6827252221221/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (15735270696629/16000000000000 : ℚ), (11/4 : ℚ), (89616446333007/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-50409346300103071/165817500000000000 : ℚ), (-4015610881170833/6455000000000000 : ℚ), (-174402189227603/366000000000000 : ℚ)]
            pairSlope := ![(593650774967393/647724609375000 : ℚ), (18070371937289/12607421875000 : ℚ), (868948758571/714843750000 : ℚ)]
            pairLower := ![(20027/43264 : ℚ), (161/256 : ℚ), (71/128 : ℚ)]
            pairUpper := ![(53/88 : ℚ), (95/127 : ℚ), (893/1280 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(397432929083/2000000000000 : ℚ),(248395580677/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30478804559/125000000000 : ℚ),(2438304364721/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3576197885597/10000000000000 : ℚ),(1788098942799/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2036737416659/5000000000000 : ℚ),(4073474833319/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(240505699299/2000000000000 : ℚ),(75158031031/625000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2479883579803/10000000000000 : ℚ),(619970894951/2500000000000 : ℚ)⟩, ⟨(4500696025433/10000000000000 : ℚ),(2250348012717/5000000000000 : ℚ)⟩, ⟨(464434109747/1250000000000 : ℚ),(3715472877977/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1001RightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10011Data) reserveBounds (by decide +kernel)

private theorem cell1001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell100RightLower) (realVector cell10LeftUpper) :=
  covered_rational_split 2 cell10010Proof cell10011Proof

private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  covered_rational_split 1 cell1000Proof cell1001Proof

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (7/8 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 1 (7/8 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-108145821713297/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (262526065121727/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-33596271743073049/104510000000000000 : ℚ), (-15861846257977183/21770000000000000 : ℚ), (-1076496339256279/1690000000000000 : ℚ)]
        pairSlope := ![(15999023543751/16329687500000 : ℚ), (109050387190329/68031250000000 : ℚ), (97726645371/66015625000 : ℚ)]
        pairLower := ![(1037/2368 : ℚ), (101/156 : ℚ), (77/128 : ℚ)]
        pairUpper := ![(843/1280 : ℚ), (263/320 : ℚ), (2047/2560 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1590379731077/5000000000000 : ℚ),(636151892431/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97231875971/200000000000 : ℚ),(4861593798551/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2689750929/25000000000 : ℚ),(1075900371601/10000000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(647586116043/2000000000000 : ℚ),(404741322527/1250000000000 : ℚ)⟩, ⟨(5888105453871/10000000000000 : ℚ),(368006590867/625000000000 : ℚ)⟩, ⟨(2733633406769/5000000000000 : ℚ),(5467266813539/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-43595982682543/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (104710192523057/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-33565731675306013/104510000000000000 : ℚ), (-16079409179961733/21770000000000000 : ℚ), (-1088698087038151/1690000000000000 : ℚ)]
        pairSlope := ![(19782330483569/20412109375000 : ℚ), (13675238567523/8503906250000 : ℚ), (489104124439/330078125000 : ℚ)]
        pairLower := ![(1037/2368 : ℚ), (101/156 : ℚ), (77/128 : ℚ)]
        pairUpper := ![(843/1280 : ℚ), (263/320 : ℚ), (2047/2560 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3113998763037/10000000000000 : ℚ),(1556999381519/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4759554205593/10000000000000 : ℚ),(2379777102797/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(32262047933/312500000000 : ℚ),(1032385533857/10000000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(792753964101/2500000000000 : ℚ),(634203171281/2000000000000 : ℚ)⟩, ⟨(2915317585233/5000000000000 : ℚ),(5830635170467/10000000000000 : ℚ)⟩, ⟨(2703237273417/5000000000000 : ℚ),(1081294909367/2000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-132237304991289/200000000000000 : ℚ)]
        slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (297966166611147/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-20733026671627411/46870000000000000 : ℚ), (-1010735998822983/1205000000000000 : ℚ), (-6196252781710191/8230000000000000 : ℚ)]
        pairSlope := ![(43312344643767/36617187500000 : ℚ), (2629015970139/1506250000000 : ℚ), (10519606361979/6429687500000 : ℚ)]
        pairLower := ![(2437/4736 : ℚ), (217/312 : ℚ), (1847/2816 : ℚ)]
        pairUpper := ![(57/80 : ℚ), (17/20 : ℚ), (133/160 : ℚ)]
        anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1944666249871/5000000000000 : ℚ),(3889332499743/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(137947299357/250000000000 : ℚ),(5517891974281/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(415755845839/2500000000000 : ℚ),(1663023383357/10000000000000 : ℚ)⟩, ⟨(3751663495673/10000000000000 : ℚ),(1875831747837/5000000000000 : ℚ)⟩, ⟨(3202229554187/10000000000000 : ℚ),(800557388547/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(2002115600969/5000000000000 : ℚ),(4004231201939/10000000000000 : ℚ)⟩, ⟨(6448090131713/10000000000000 : ℚ),(3224045065857/5000000000000 : ℚ)⟩, ⟨(3035606553727/5000000000000 : ℚ),(1214242621491/2000000000000 : ℚ)⟩] }
      { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-53506704357509/80000000000000 : ℚ)]
        slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (119289156767847/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-20829864646390389/46870000000000000 : ℚ), (-20543540955571/24100000000000 : ℚ), (-9427540405135979/12345000000000000 : ℚ)]
        pairSlope := ![(1076817026449/915429687500 : ℚ), (52878931574469/30125000000000 : ℚ), (6335905937383/3857812500000 : ℚ)]
        pairLower := ![(2437/4736 : ℚ), (217/312 : ℚ), (1847/2816 : ℚ)]
        pairUpper := ![(57/80 : ℚ), (17/20 : ℚ), (133/160 : ℚ)]
        anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1910953727053/5000000000000 : ℚ),(3821907454107/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2711117199269/5000000000000 : ℚ),(5422234398539/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(402170819613/2500000000000 : ℚ),(1608683278453/10000000000000 : ℚ)⟩, ⟨(3684165527169/10000000000000 : ℚ),(368416552717/1000000000000 : ℚ)⟩, ⟨(195963050337/625000000000 : ℚ),(3135408805393/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(984234077153/2500000000000 : ℚ),(3936936308613/10000000000000 : ℚ)⟩, ⟨(6395905607911/10000000000000 : ℚ),(799488200989/1250000000000 : ℚ)⟩, ⟨(6015366049657/10000000000000 : ℚ),(3007683024829/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 1 (15/16 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-98386129040501/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (247348820472813/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-25940109391704953/79390000000000000 : ℚ), (-18774982134048939/29930000000000000 : ℚ), (-2890671717380639/5005000000000000 : ℚ)]
          pairSlope := ![(613329184852209/620234375000000 : ℚ), (85269292705387/58457031250000 : ℚ), (2723352269373/1955078125000 : ℚ)]
          pairLower := ![(2291/5184 : ℚ), (87/142 : ℚ), (37/64 : ℚ)]
          pairUpper := ![(37/56 : ℚ), (199/256 : ℚ), (3961/5120 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(144685483883/500000000000 : ℚ),(2893709677661/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4580533712459/10000000000000 : ℚ),(229026685623/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(551368897927/5000000000000 : ℚ),(220547559171/2000000000000 : ℚ)⟩, ⟨(665983486841/2500000000000 : ℚ),(532786789473/2000000000000 : ℚ)⟩, ⟨(2277501780801/10000000000000 : ℚ),(1138750890401/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(2500427025087/5000000000000 : ℚ),(200034162007/400000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-39592227477961/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (19696801309163/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12961823685518879/39695000000000000 : ℚ), (-9489889421012727/14965000000000000 : ℚ), (-5836407316267813/10010000000000000 : ℚ)]
          pairSlope := ![(242738613923967/248093750000000 : ℚ), (34122839624077/23382812500000 : ℚ), (2721139368243/1955078125000 : ℚ)]
          pairLower := ![(2291/5184 : ℚ), (87/142 : ℚ), (37/64 : ℚ)]
          pairUpper := ![(37/56 : ℚ), (199/256 : ℚ), (3961/5120 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(353502031053/1250000000000 : ℚ),(113120649937/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2238272876041/5000000000000 : ℚ),(4476545752083/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(66163775937/625000000000 : ℚ),(1058620414993/10000000000000 : ℚ)⟩, ⟨(2599471125041/10000000000000 : ℚ),(1299735562521/5000000000000 : ℚ)⟩, ⟨(1107974632233/5000000000000 : ℚ),(2215949264467/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(4937088632709/10000000000000 : ℚ),(493708863271/1000000000000 : ℚ)⟩] }
      )
      (.split 3 (3/8 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-70906575860499/200000000000000 : ℚ), (-17/10 : ℚ), (-81300008577743/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (201255005583549/200000000000000 : ℚ), (27/10 : ℚ), (219355868895039/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-421315557402219911/1473870000000000000 : ℚ), (-169204780568171/314000000000000 : ℚ), (-5707313745324263/11970000000000000 : ℚ)]
            pairSlope := ![(2577769943035859/2878652343750000 : ℚ), (16310885954391/12265625000000 : ℚ), (1792531608751/1461181640625 : ℚ)]
            pairLower := ![(4799/10816 : ℚ), (73/128 : ℚ), (71/128 : ℚ)]
            pairUpper := ![(3371/5632 : ℚ), (167/224 : ℚ), (5741/8192 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2085487525307/10000000000000 : ℚ),(521371881327/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2391176722873/10000000000000 : ℚ),(1195588361437/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(3726944547843/10000000000000 : ℚ),(931736136961/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2031072860139/5000000000000 : ℚ),(4062145720279/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(557310206761/5000000000000 : ℚ),(1114620413523/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(509179173943/2500000000000 : ℚ),(2036716695773/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2501263739523/10000000000000 : ℚ),(625315934881/2500000000000 : ℚ)⟩, ⟨(565685224937/1250000000000 : ℚ),(4525481799497/10000000000000 : ℚ)⟩, ⟨(3829248304523/10000000000000 : ℚ),(957312076131/2500000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-5672289146151/16000000000000 : ℚ), (-7/4 : ℚ), (-32601119885737/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (79646802470961/80000000000000 : ℚ), (11/4 : ℚ), (87030401743527/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10495899042623219/36846750000000000 : ℚ), (-85292248260727/157000000000000 : ℚ), (-5740268793947641/11970000000000000 : ℚ)]
            pairSlope := ![(508492643430343/575730468750000 : ℚ), (3254931531999/2453125000000 : ℚ), (1784204775719/1461181640625 : ℚ)]
            pairLower := ![(4799/10816 : ℚ), (73/128 : ℚ), (71/128 : ℚ)]
            pairUpper := ![(3371/5632 : ℚ), (167/224 : ℚ), (5741/8192 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(405163510439/2000000000000 : ℚ),(506454388049/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(291081427551/1250000000000 : ℚ),(2328651420409/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(144812368129/400000000000 : ℚ),(1810154601613/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1977963675989/5000000000000 : ℚ),(3955927351979/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1070240043279/10000000000000 : ℚ),(13378000541/125000000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(152368190479/625000000000 : ℚ),(487578209533/2000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩, ⟨(3761780136553/10000000000000 : ℚ),(1880890068277/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-101746749585559/200000000000000 : ℚ), (-17/10 : ℚ), (-20795185317229/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (252635306020677/200000000000000 : ℚ), (27/10 : ℚ), (256106309668227/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-143919156147927913/364900000000000000 : ℚ), (-169204780568171/314000000000000 : ℚ), (-8499292939911751/13490000000000000 : ℚ)]
            pairSlope := ![(3113040353055061/2850781250000000 : ℚ), (16310885954391/12265625000000 : ℚ), (479650544541/329345703125 : ℚ)]
            pairLower := ![(11017/21632 : ℚ), (73/128 : ℚ), (161/256 : ℚ)]
            pairUpper := ![(933/1408 : ℚ), (167/224 : ℚ), (7789/10240 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2992551458397/10000000000000 : ℚ),(1496275729199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1529057743913/5000000000000 : ℚ),(3058115487827/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(187137263719/400000000000 : ℚ),(292401974561/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47427094383/100000000000 : ℚ),(4742709438301/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1617372382253/10000000000000 : ℚ),(808686191127/5000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(822987575533/2500000000000 : ℚ),(3291950302133/10000000000000 : ℚ)⟩, ⟨(565685224937/1250000000000 : ℚ),(4525481799497/10000000000000 : ℚ)⟩, ⟨(597173779263/1250000000000 : ℚ),(955478046821/2000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-1638802890271/3200000000000 : ℚ), (-7/4 : ℚ), (-41884495248747/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (20130289810257/16000000000000 : ℚ), (11/4 : ℚ), (20415055415469/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3518402642561619/8900000000000000 : ℚ), (-85292248260727/157000000000000 : ℚ), (-859169435634321/1349000000000000 : ℚ)]
            pairSlope := ![(75320761403173/69531250000000 : ℚ), (3254931531999/2453125000000 : ℚ), (1919223782829/1317382812500 : ℚ)]
            pairLower := ![(11017/21632 : ℚ), (73/128 : ℚ), (161/256 : ℚ)]
            pairUpper := ![(933/1408 : ℚ), (167/224 : ℚ), (7789/10240 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(23411469861/80000000000 : ℚ),(1463216866313/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2991749660623/10000000000000 : ℚ),(186984353789/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4575065865967/10000000000000 : ℚ),(285941616623/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4639785321697/10000000000000 : ℚ),(2319892660849/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(390929429203/2500000000000 : ℚ),(1563717716813/10000000000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(3224907182939/10000000000000 : ℚ),(161245359147/500000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩, ⟨(2356241544889/5000000000000 : ℚ),(4712483089779/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (15/16 : ℚ)
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-25005650099379/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (287632591596837/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8882232897061969/19485000000000000 : ℚ), (-28238754903769/35468750000000 : ℚ), (-11802841780017183/16990000000000000 : ℚ)]
            pairSlope := ![(366130342334141/304453125000000 : ℚ), (3729703214061/2216796875000 : ℚ), (206503828816593/132734375000000 : ℚ)]
            pairLower := ![(10823/20608 : ℚ), (89/127 : ℚ), (895/1408 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (13/16 : ℚ), (181/224 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3677301485201/10000000000000 : ℚ),(1838650742601/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1065305894803/2000000000000 : ℚ),(166454046063/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(109830234739/625000000000 : ℚ),(70291350233/400000000000 : ℚ)⟩, ⟨(765795776883/2000000000000 : ℚ),(59827795069/156250000000 : ℚ)⟩, ⟨(2942354711897/10000000000000 : ℚ),(1471177355949/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2812111309303/5000000000000 : ℚ),(5624222618607/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-10107447952117/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (115032685953339/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1984025317198353/4330000000000000 : ℚ), (-1834712855287821/2270000000000000 : ℚ), (-11954218841588581/16990000000000000 : ℚ)]
            pairSlope := ![(10118537353617/8457031250000 : ℚ), (468323605134/277099609375 : ℚ), (206988027262863/132734375000000 : ℚ)]
            pairLower := ![(10823/20608 : ℚ), (89/127 : ℚ), (895/1408 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (13/16 : ℚ), (181/224 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90245071001/250000000000 : ℚ),(3609802840041/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(653594806553/1250000000000 : ℚ),(209150338097/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(850800016093/5000000000000 : ℚ),(1701600032187/10000000000000 : ℚ)⟩, ⟨(235094410139/625000000000 : ℚ),(150460422489/400000000000 : ℚ)⟩, ⟨(575288962949/2000000000000 : ℚ),(1438222407373/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1391150253241/2500000000000 : ℚ),(1112920202593/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-120444372389029/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (56189408975289/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2820193315443259543/6445970000000000000 : ℚ), (-107920387990377/155000000000000 : ℚ), (-2453959970471757/3506000000000000 : ℚ)]
            pairSlope := ![(11798722306513377/10071828125000000 : ℚ), (59933208558781/38750000000000 : ℚ), (535068673923/342382812500 : ℚ)]
            pairLower := ![(5371/10368 : ℚ), (189/284 : ℚ), (1307/2048 : ℚ)]
            pairUpper := ![(947/1348 : ℚ), (55/71 : ℚ), (259/320 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(885620385213/2500000000000 : ℚ),(3542481540853/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5202723053267/10000000000000 : ℚ),(1300680763317/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(338690049907/2000000000000 : ℚ),(26460160149/156250000000 : ℚ)⟩, ⟨(3330330640883/10000000000000 : ℚ),(832582660221/2500000000000 : ℚ)⟩, ⟨(2974083895079/10000000000000 : ℚ),(74352097377/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(192731294637/500000000000 : ℚ),(3854625892741/10000000000000 : ℚ)⟩, ⟨(1003718007381/2000000000000 : ℚ),(2509295018453/5000000000000 : ℚ)⟩, ⟨(2824713632347/5000000000000 : ℚ),(1129885452939/2000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-77841188567/128000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (112281248665751/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1416288954585735031/3222985000000000000 : ℚ), (-341523635997/484375000000 : ℚ), (-6214408210475131/8765000000000000 : ℚ)]
            pairSlope := ![(58647817235266029/50359140625000000 : ℚ), (60055955060651/38750000000000 : ℚ), (670490128621/427978515625 : ℚ)]
            pairLower := ![(5371/10368 : ℚ), (189/284 : ℚ), (1307/2048 : ℚ)]
            pairUpper := ![(947/1348 : ℚ), (55/71 : ℚ), (259/320 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(139002122441/400000000000 : ℚ),(1737526530513/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(510369312117/1000000000000 : ℚ),(5103693121171/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(81933301467/500000000000 : ℚ),(1638666029341/10000000000000 : ℚ)⟩, ⟨(3263206266797/10000000000000 : ℚ),(1631603133399/5000000000000 : ℚ)⟩, ⟨(116321632429/400000000000 : ℚ),(1454020405363/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3787173822697/10000000000000 : ℚ),(1893586911349/5000000000000 : ℚ)⟩, ⟨(4954923310759/10000000000000 : ℚ),(123873082769/250000000000 : ℚ)⟩, ⟨(5590001325209/10000000000000 : ℚ),(559000132521/1000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (1/16 : ℚ)
        (.split 3 (3/8 : ℚ)
          (.cell
            { offset := ![(-40111377951451/200000000000000 : ℚ), (-19034932750281/40000000000000 : ℚ), (-17/10 : ℚ), (-107360670075919/200000000000000 : ℚ)]
              slope := ![(140593227383439/200000000000000 : ℚ), (242234106913179/200000000000000 : ℚ), (27/10 : ℚ), (261324390673323/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-88117231882285761/214210000000000000 : ℚ), (-49226452755903/70000000000000 : ℚ), (-34279024189221/57500000000000 : ℚ)]
              pairSlope := ![(186988453619649/167351562500000 : ℚ), (974183078609/625000000000 : ℚ), (1263940657639/898437500000 : ℚ)]
              pairLower := ![(22711/43136 : ℚ), (37/56 : ℚ), (1733/2816 : ℚ)]
              pairUpper := ![(233/352 : ℚ), (11/14 : ℚ), (191/256 : ℚ)]
              anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(349906852027/1250000000000 : ℚ),(2799254816217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3157666766937/10000000000000 : ℚ),(1578833383469/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(70090887417/156250000000 : ℚ),(4485816794689/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(604917571003/1250000000000 : ℚ),(193573622721/400000000000 : ℚ)⟩]
              lowerPowers := ![⟨(221146595191/1250000000000 : ℚ),(1769172761529/10000000000000 : ℚ)⟩, ⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(269617428997/1000000000000 : ℚ),(2696174289971/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1641216217369/5000000000000 : ℚ),(3282432434739/10000000000000 : ℚ)⟩, ⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(2267316714177/5000000000000 : ℚ),(906926685671/2000000000000 : ℚ)⟩] }
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-7655269959909/16000000000000 : ℚ), (-7/4 : ℚ), (-43273631007247/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (19277657238631/16000000000000 : ℚ), (11/4 : ℚ), (20843366670687/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-265148771376719567/642630000000000000 : ℚ), (-49861254983167/70000000000000 : ℚ), (-1107725284439693/1840000000000000 : ℚ)]
              pairSlope := ![(1113645457185679/1004109375000000 : ℚ), (1952850349869/1250000000000 : ℚ), (10104540970579/7187500000000 : ℚ)]
              pairLower := ![(22711/43136 : ℚ), (37/56 : ℚ), (1733/2816 : ℚ)]
              pairUpper := ![(233/352 : ℚ), (11/14 : ℚ), (191/256 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(34175312321/125000000000 : ℚ),(2734024985681/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3090973643373/10000000000000 : ℚ),(1545486821687/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(1095321434013/2500000000000 : ℚ),(4381285736053/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592141098599/1250000000000 : ℚ),(4737128788793/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(342665245917/2000000000000 : ℚ),(856663114793/5000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(526303495373/2000000000000 : ℚ),(1315758738433/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(321541074157/1000000000000 : ℚ),(3215410741571/10000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(4468706744243/10000000000000 : ℚ),(1117176686061/2500000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-40111377951451/200000000000000 : ℚ), (-126012570031289/200000000000000 : ℚ), (-17/10 : ℚ), (-130674127235423/200000000000000 : ℚ)]
              slope := ![(140593227383439/200000000000000 : ℚ), (289056296044503/200000000000000 : ℚ), (27/10 : ℚ), (59148713322081/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-3242910785026019/6134650000000000 : ℚ), (-49226452755903/70000000000000 : ℚ), (-983759555927801/1322000000000000 : ℚ)]
              pairSlope := ![(1563579559127179/1198173828125000 : ℚ), (974183078609/625000000000 : ℚ), (5207960273483/3227539062500 : ℚ)]
              pairLower := ![(50609/86272 : ℚ), (37/56 : ℚ), (3827/5632 : ℚ)]
              pairUpper := ![(63/88 : ℚ), (11/14 : ℚ), (51/64 : ℚ)]
              anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1853126029871/5000000000000 : ℚ),(3706252059743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3843356683393/10000000000000 : ℚ),(1921678341697/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(2676447185597/5000000000000 : ℚ),(1070578874239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5476732715007/10000000000000 : ℚ),(668546474/1220703125 : ℚ)⟩]
              lowerPowers := ![⟨(2369006774083/10000000000000 : ℚ),(592251693521/2500000000000 : ℚ)⟩, ⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(1761565141689/5000000000000 : ℚ),(3523130283379/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(4056171121671/10000000000000 : ℚ),(507021390209/1250000000000 : ℚ)⟩, ⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-50942505577261/80000000000000 : ℚ), (-7/4 : ℚ), (-52862559141137/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (115618856099549/80000000000000 : ℚ), (11/4 : ℚ), (118373280734379/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-653518829432517259/1226930000000000000 : ℚ), (-49861254983167/70000000000000 : ℚ), (-4987315982800857/6610000000000000 : ℚ)]
              pairSlope := ![(6236256376447339/4792695312500000 : ℚ), (1952850349869/1250000000000 : ℚ), (10450354443243/6455078125000 : ℚ)]
              pairLower := ![(50609/86272 : ℚ), (37/56 : ℚ), (3827/5632 : ℚ)]
              pairUpper := ![(63/88 : ℚ), (11/14 : ℚ), (51/64 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1819375199187/5000000000000 : ℚ),(29110003187/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(943974270377/2500000000000 : ℚ),(3775897081509/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(5255402549979/10000000000000 : ℚ),(262770127499/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(336287729359/625000000000 : ℚ),(1076120733949/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2306663253247/10000000000000 : ℚ),(9010403333/39062500000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(431964948043/1250000000000 : ℚ),(691143916869/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(249309702189/625000000000 : ℚ),(159558209401/400000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-114617861192483/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (54462288396231/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-97051312248367841/220095000000000000 : ℚ), (-3974258084526161/6455000000000000 : ℚ), (-5317421410553011/8070000000000000 : ℚ)]
            pairSlope := ![(4048510057796347/3438984375000000 : ℚ), (72293239436473/50429687500000 : ℚ), (19006005493993/12609375000000 : ℚ)]
            pairLower := ![(11239/21632 : ℚ), (161/256 : ℚ), (277/448 : ℚ)]
            pairUpper := ![(31/44 : ℚ), (95/127 : ℚ), (511/640 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3371113564483/10000000000000 : ℚ),(842778391121/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1260701120283/2500000000000 : ℚ),(5042804481133/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6667510779/39062500000 : ℚ),(68275310377/400000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(682629020379/2500000000000 : ℚ),(2730516081517/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3884671924457/10000000000000 : ℚ),(1942335962229/5000000000000 : ℚ)⟩, ⟨(4566502373337/10000000000000 : ℚ),(2283251186669/5000000000000 : ℚ)⟩, ⟨(1089131944703/2000000000000 : ℚ),(1361414930879/2500000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-46254765273007/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (21746024311187/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-32497207334305387/73365000000000000 : ℚ), (-4015610881170833/6455000000000000 : ℚ), (-1345146787256501/2017500000000000 : ℚ)]
            pairSlope := ![(33544682953067/28658203125000 : ℚ), (18070371937289/12607421875000 : ℚ), (2379170841817/1576171875000 : ℚ)]
            pairLower := ![(11239/21632 : ℚ), (161/256 : ℚ), (277/448 : ℚ)]
            pairUpper := ![(31/44 : ℚ), (95/127 : ℚ), (511/640 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3303911805213/10000000000000 : ℚ),(1651955902607/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2471139126271/5000000000000 : ℚ),(4942278252543/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1651905661521/10000000000000 : ℚ),(825952830761/5000000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(2665660437507/10000000000000 : ℚ),(666415109377/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3817242915081/10000000000000 : ℚ),(1908621457541/5000000000000 : ℚ)⟩, ⟨(4500696025433/10000000000000 : ℚ),(2250348012717/5000000000000 : ℚ)⟩, ⟨(1076942565631/2000000000000 : ℚ),(1346178207039/2500000000000 : ℚ)⟩] }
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

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-65104145947313/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (190722252382857/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-395404812537297/2663750000000000 : ℚ), (-323902179167771/590000000000000 : ℚ), (-95136285064431/242500000000000 : ℚ)]
          pairSlope := ![(12766022610939/20810546875000 : ℚ), (193297186523/144042968750 : ℚ), (2517702098929/2273437500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (107/184 : ℚ), (609/1280 : ℚ)]
          pairUpper := ![(5371/10368 : ℚ), (273/368 : ℚ), (45/64 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(957413910989/5000000000000 : ℚ),(1914827821979/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(706378712529/2000000000000 : ℚ),(1765946781323/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1156906022703/5000000000000 : ℚ),(2313812045407/10000000000000 : ℚ)⟩, ⟨(672929823839/5000000000000 : ℚ),(1345859647679/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(338690049907/2000000000000 : ℚ),(26460160149/156250000000 : ℚ)⟩, ⟨(2232646886831/5000000000000 : ℚ),(4465293773663/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-25999432635593/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (75359219899139/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-311701464280629/2131000000000000 : ℚ), (-163316307779447/295000000000000 : ℚ), (-381574130071749/970000000000000 : ℚ)]
          pairSlope := ![(99670446482571/166484375000000 : ℚ), (24692592624939/18437500000000 : ℚ), (2499324633737/2273437500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (107/184 : ℚ), (609/1280 : ℚ)]
          pairUpper := ![(5371/10368 : ℚ), (273/368 : ℚ), (45/64 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232137791389/1250000000000 : ℚ),(1857102331113/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(856354771581/2500000000000 : ℚ),(137016763453/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2251937719689/10000000000000 : ℚ),(225193771969/1000000000000 : ℚ)⟩, ⟨(259358289849/2000000000000 : ℚ),(648395724623/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(81933301467/500000000000 : ℚ),(1638666029341/10000000000000 : ℚ)⟩, ⟨(175964787483/400000000000 : ℚ),(1099779921769/2500000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-17835058366717/40000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (46500901175511/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-307223113211413/1217500000000000 : ℚ), (-35438052564049/53000000000000 : ℚ), (-222700373152533/432500000000000 : ℚ)]
          pairSlope := ![(7965011017593/9511718750000 : ℚ), (12534415479081/8281250000000 : ℚ), (439175041541/337890625000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (235/368 : ℚ), (1401/2560 : ℚ)]
          pairUpper := ![(385/648 : ℚ), (18/23 : ℚ), (3/4 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1311401350493/5000000000000 : ℚ),(2622802700987/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1076409749433/2500000000000 : ℚ),(4305638997733/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2979161985729/10000000000000 : ℚ),(297916198573/1000000000000 : ℚ)⟩, ⟨(1963970946749/10000000000000 : ℚ),(7855883787/40000000000 : ℚ)⟩]
          upperPowers := ![⟨(2451836205363/10000000000000 : ℚ),(612959051341/2500000000000 : ℚ)⟩, ⟨(5159060329917/10000000000000 : ℚ),(2579530164959/5000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-35820369243117/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (18481052080557/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1222131265956779/4870000000000000 : ℚ), (-358638523737379/530000000000000 : ℚ), (-897449533090827/1730000000000000 : ℚ)]
          pairSlope := ![(125470725370227/152187500000000 : ℚ), (50211713664499/33125000000000 : ℚ), (437947312961/337890625000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (235/368 : ℚ), (1401/2560 : ℚ)]
          pairUpper := ![(385/648 : ℚ), (18/23 : ℚ), (3/4 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1279298901539/5000000000000 : ℚ),(2558597803079/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4200239109217/10000000000000 : ℚ),(2100119554609/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2913098166691/10000000000000 : ℚ),(728274541673/2500000000000 : ℚ)⟩, ⟨(952829011057/5000000000000 : ℚ),(381131604423/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1194416362811/5000000000000 : ℚ),(2388832725623/10000000000000 : ℚ)⟩, ⟨(637027019013/1250000000000 : ℚ),(1019243230421/2000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-53954926268923/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (6777940004703/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-109794062397809/733750000000000 : ℚ), (-2383594186278089/5515000000000000 : ℚ), (-978989759416827/3205000000000000 : ℚ)]
          pairSlope := ![(1769208897907/2866210937500 : ℚ), (8002434449841/6893750000000 : ℚ), (2403079928857/2503906250000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (83/160 : ℚ), (133/320 : ℚ)]
          pairUpper := ![(1467/2816 : ℚ), (217/312 : ℚ), (341/512 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1586909596143/10000000000000 : ℚ),(99181849759/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1568967593681/5000000000000 : ℚ),(3137935187363/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(934317512433/10000000000000 : ℚ),(467158756217/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1719305890479/10000000000000 : ℚ),(21491323631/125000000000 : ℚ)⟩, ⟨(3751663495673/10000000000000 : ℚ),(1875831747837/5000000000000 : ℚ)⟩, ⟨(333739744129/1000000000000 : ℚ),(3337397441291/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-21472154968933/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (66720925347241/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-86567333698409/587000000000000 : ℚ), (-478685505037721/1103000000000000 : ℚ), (-244370306999117/801250000000000 : ℚ)]
          pairSlope := ![(13815839800543/22929687500000 : ℚ), (39766024821081/34468750000000 : ℚ), (2376069486799/2503906250000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (83/160 : ℚ), (133/320 : ℚ)]
          pairUpper := ![(1467/2816 : ℚ), (217/312 : ℚ), (341/512 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(766862677461/5000000000000 : ℚ),(1533725354923/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(606553866793/2000000000000 : ℚ),(1516384666983/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(894189513199/10000000000000 : ℚ),(2235473783/25000000000 : ℚ)⟩]
          upperPowers := ![⟨(832076063231/5000000000000 : ℚ),(1664152126463/10000000000000 : ℚ)⟩, ⟨(3684165527169/10000000000000 : ℚ),(368416552717/1000000000000 : ℚ)⟩, ⟨(1635129499999/5000000000000 : ℚ),(3270258999999/10000000000000 : ℚ)⟩] }
      )
      (.split 0 (3/16 : ℚ)
        (.split 1 (15/16 : ℚ)
          (.cell
            { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-81092601325441/200000000000000 : ℚ)]
              slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (219003357526137/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-21577195941241/85250000000000 : ℚ), (-2027620503503419/3265000000000000 : ℚ), (-14328630716977959/31615000000000000 : ℚ)]
              pairSlope := ![(22358780286323/26640625000000 : ℚ), (9399807730382511/6530000000000000 : ℚ), (7408664466041/6174804687500 : ℚ)]
              pairLower := ![(13/32 : ℚ), (100/157 : ℚ), (2669/5120 : ℚ)]
              pairUpper := ![(805/1352 : ℚ), (29/39 : ℚ), (871/1216 : ℚ)]
              anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238507650957/1000000000000 : ℚ),(2385076509571/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(811123546393/2000000000000 : ℚ),(2027808865983/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2958495673453/10000000000000 : ℚ),(1479247836727/5000000000000 : ℚ)⟩, ⟨(1722313693779/10000000000000 : ℚ),(86115684689/500000000000 : ℚ)⟩]
              upperPowers := ![⟨(2466106396519/10000000000000 : ℚ),(61652659913/250000000000 : ℚ)⟩, ⟨(449365943801/1000000000000 : ℚ),(4493659438011/10000000000000 : ℚ)⟩, ⟨(4061891946213/10000000000000 : ℚ),(2030945973107/5000000000000 : ℚ)⟩] }
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-32516411866271/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (86886431176193/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1287593017647271/5115000000000000 : ℚ), (-4097947231326777/6530000000000000 : ℚ), (-43204878333231211/94845000000000000 : ℚ)]
              pairSlope := ![(26417793252461/31968750000000 : ℚ), (9399214751153877/6530000000000000 : ℚ), (22111897094837/18524414062500 : ℚ)]
              pairLower := ![(13/32 : ℚ), (100/157 : ℚ), (2669/5120 : ℚ)]
              pairUpper := ![(805/1352 : ℚ), (29/39 : ℚ), (871/1216 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2322600847589/10000000000000 : ℚ),(232260084759/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3949383235281/10000000000000 : ℚ),(1974691617641/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(289251723839/1000000000000 : ℚ),(2892517238391/10000000000000 : ℚ)⟩, ⟨(333423480687/2000000000000 : ℚ),(416779350859/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(480598891489/2000000000000 : ℚ),(1201497228723/5000000000000 : ℚ)⟩, ⟨(4427584158389/10000000000000 : ℚ),(442758415839/1000000000000 : ℚ)⟩, ⟨(3994685518681/10000000000000 : ℚ),(1997342759341/5000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-75219349543393/200000000000000 : ℚ)]
              slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (41775563529117/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-85026488749221/335000000000000 : ℚ), (-2147851833662551/3890000000000000 : ℚ), (-10238993240563623/24920000000000000 : ℚ)]
              pairSlope := ![(8804327850439/10468750000000 : ℚ), (325419235855461/243125000000000 : ℚ), (8818742043159/7787500000000 : ℚ)]
              pairLower := ![(13/32 : ℚ), (29/48 : ℚ), (317/640 : ℚ)]
              pairUpper := ![(105/176 : ℚ), (51/71 : ℚ), (1703/2432 : ℚ)]
              anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1106166905049/5000000000000 : ℚ),(2212333810099/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3868107734177/10000000000000 : ℚ),(1934053867089/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2565211944147/10000000000000 : ℚ),(641302986037/2500000000000 : ℚ)⟩, ⟨(60011442983/400000000000 : ℚ),(93767879661/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(2479287577613/10000000000000 : ℚ),(1239643788807/5000000000000 : ℚ)⟩, ⟨(1023250445961/2500000000000 : ℚ),(818600356769/2000000000000 : ℚ)⟩, ⟨(47762595811/125000000000 : ℚ),(3821007664881/10000000000000 : ℚ)⟩] }
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-30119398667397/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (16550794361849/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-169138583866619/670000000000000 : ℚ), (-1082912844218777/1945000000000000 : ℚ), (-10273576412644109/24920000000000000 : ℚ)]
              pairSlope := ![(17338919178867/20937500000000 : ℚ), (81177560851719/60781250000000 : ℚ), (43795692792193/38937500000000 : ℚ)]
              pairLower := ![(13/32 : ℚ), (29/48 : ℚ), (317/640 : ℚ)]
              pairUpper := ![(105/176 : ℚ), (51/71 : ℚ), (1703/2432 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1075692809549/5000000000000 : ℚ),(2151385619099/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3761544173147/10000000000000 : ℚ),(940386043287/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(100055526769/400000000000 : ℚ),(1250694084613/5000000000000 : ℚ)⟩, ⟨(289699695223/2000000000000 : ℚ),(362124619029/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(604019201163/2500000000000 : ℚ),(2416076804653/10000000000000 : ℚ)⟩, ⟨(4025849405877/10000000000000 : ℚ),(2012924702939/5000000000000 : ℚ)⟩, ⟨(1876767469431/5000000000000 : ℚ),(3753534938863/10000000000000 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-76700033005861/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (211457333532303/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6260266229807/25000000000000 : ℚ), (-3825971873829267/7250000000000000 : ℚ), (-3020102726001/7000000000000 : ℚ)]
            pairSlope := ![(8456517969097/10156250000000 : ℚ), (29549740819791/22656250000000 : ℚ), (2560846304799/2187500000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (187/320 : ℚ), (1/2 : ℚ)]
            pairUpper := ![(13/22 : ℚ), (61/85 : ℚ), (23/32 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22558833237/100000000000 : ℚ),(2255883323701/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1957938273447/5000000000000 : ℚ),(783175309379/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2344592633753/10000000000000 : ℚ),(1172296316877/5000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2416049417369/10000000000000 : ℚ),(241604941737/1000000000000 : ℚ)⟩, ⟨(510351585247/1250000000000 : ℚ),(4082812681977/10000000000000 : ℚ)⟩, ⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-1228935367367/3200000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (83806181776449/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12449588515681/50000000000000 : ℚ), (-3855027023664809/7250000000000000 : ℚ), (-3033248419809/7000000000000 : ℚ)]
            pairSlope := ![(16648645639461/20312500000000 : ℚ), (3683025374429/2832031250000 : ℚ), (1273063951699/1093750000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (187/320 : ℚ), (1/2 : ℚ)]
            pairUpper := ![(13/22 : ℚ), (61/85 : ℚ), (23/32 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87781097669/400000000000 : ℚ),(1097263720863/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3809371898929/10000000000000 : ℚ),(380937189893/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(228245370549/1000000000000 : ℚ),(2282453705491/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1176662332353/5000000000000 : ℚ),(2353324664707/10000000000000 : ℚ)⟩, ⟨(2007821058493/5000000000000 : ℚ),(4015642116987/10000000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-97253817618693/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (49110522584463/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-11799968462189903/41126000000000000 : ℚ), (-323902179167771/590000000000000 : ℚ), (-19405399933338551/29990000000000000 : ℚ)]
          pairSlope := ![(2927824609186341/3212968750000000 : ℚ), (193297186523/144042968750 : ℚ), (875139531729/585742187500 : ℚ)]
          pairLower := ![(8/19 : ℚ), (107/184 : ℚ), (3107/5120 : ℚ)]
          pairUpper := ![(3265/5184 : ℚ), (273/368 : ℚ), (77/96 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(715101600137/2500000000000 : ℚ),(2860406400549/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(568408826209/1250000000000 : ℚ),(4547270609673/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(96762758863/1000000000000 : ℚ),(967627588631/10000000000000 : ℚ)⟩, ⟨(1156906022703/5000000000000 : ℚ),(2313812045407/10000000000000 : ℚ)⟩, ⟨(32449088519/125000000000 : ℚ),(2595927081521/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2870047737549/10000000000000 : ℚ),(57400954751/200000000000 : ℚ)⟩, ⟨(2232646886831/5000000000000 : ℚ),(4465293773663/10000000000000 : ℚ)⟩, ⟨(110261177079/200000000000 : ℚ),(5513058853951/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-39128177856821/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (97747875695767/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-29410403046879139/102815000000000000 : ℚ), (-163316307779447/295000000000000 : ℚ), (-9815353978321379/14995000000000000 : ℚ)]
          pairSlope := ![(577985339815119/642593750000000 : ℚ), (24692592624939/18437500000000 : ℚ), (2190526826679/1464355468750 : ℚ)]
          pairLower := ![(8/19 : ℚ), (107/184 : ℚ), (3107/5120 : ℚ)]
          pairUpper := ![(3265/5184 : ℚ), (273/368 : ℚ), (77/96 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1397434923457/5000000000000 : ℚ),(558973969383/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2221542629449/5000000000000 : ℚ),(4443085258899/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(926669910813/10000000000000 : ℚ),(463334955407/5000000000000 : ℚ)⟩, ⟨(2251937719689/10000000000000 : ℚ),(225193771969/1000000000000 : ℚ)⟩, ⟨(506379422829/2000000000000 : ℚ),(1265948557073/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1402232518459/5000000000000 : ℚ),(2804465036919/10000000000000 : ℚ)⟩, ⟨(175964787483/400000000000 : ℚ),(1099779921769/2500000000000 : ℚ)⟩, ⟨(5452599549717/10000000000000 : ℚ),(2726299774859/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-121611036294481/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (282657424783959/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-30956755378539/76250000000000 : ℚ), (-35438052564049/53000000000000 : ℚ), (-40491094488805513/53110000000000000 : ℚ)]
          pairSlope := ![(170764402272957/152500000000000 : ℚ), (12534415479081/8281250000000 : ℚ), (2137323232023/1296630859375 : ℚ)]
          pairLower := ![(1/2 : ℚ), (235/368 : ℚ), (6763/10240 : ℚ)]
          pairUpper := ![(223/324 : ℚ), (18/23 : ℚ), (5/6 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(357679518513/1000000000000 : ℚ),(3576795185131/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2617198377629/5000000000000 : ℚ),(5234396755259/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(2979161985729/10000000000000 : ℚ),(297916198573/1000000000000 : ℚ)⟩, ⟨(815654941813/2500000000000 : ℚ),(3262619767253/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1823566506939/5000000000000 : ℚ),(3647133013879/10000000000000 : ℚ)⟩, ⟨(5159060329917/10000000000000 : ℚ),(2579530164959/5000000000000 : ℚ)⟩, ⟨(764048009577/1250000000000 : ℚ),(6112384076617/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-49130759702497/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (112984974155911/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-124205260540181/305000000000000 : ℚ), (-358638523737379/530000000000000 : ℚ), (-41080280738706903/53110000000000000 : ℚ)]
          pairSlope := ![(84771890899839/76250000000000 : ℚ), (50211713664499/33125000000000 : ℚ), (8583816010851/5186523437500 : ℚ)]
          pairLower := ![(1/2 : ℚ), (235/368 : ℚ), (6763/10240 : ℚ)]
          pairUpper := ![(223/324 : ℚ), (18/23 : ℚ), (5/6 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(877334994687/2500000000000 : ℚ),(3509339978749/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102713612869/200000000000 : ℚ),(5135680643451/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(2913098166691/10000000000000 : ℚ),(728274541673/2500000000000 : ℚ)⟩, ⟨(3195644312309/10000000000000 : ℚ),(319564431231/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3579642002391/10000000000000 : ℚ),(447455250299/1250000000000 : ℚ)⟩, ⟨(637027019013/1250000000000 : ℚ),(1019243230421/2000000000000 : ℚ)⟩, ⟨(3028458157963/5000000000000 : ℚ),(6056916315927/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-86768151801459/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (228532901823783/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17866737378543341/60605000000000000 : ℚ), (-2383594186278089/5515000000000000 : ℚ), (-515243494256847/920000000000000 : ℚ)]
          pairSlope := ![(219378580564253/236738281250000 : ℚ), (8002434449841/6893750000000 : ℚ), (197247234749/143750000000 : ℚ)]
          pairLower := ![(1117/2624 : ℚ), (83/160 : ℚ), (719/1280 : ℚ)]
          pairUpper := ![(895/1408 : ℚ), (217/312 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2552004464747/10000000000000 : ℚ),(638001116187/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2116045387257/5000000000000 : ℚ),(846418154903/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(199329336057/2000000000000 : ℚ),(498323340143/5000000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(2107177333323/10000000000000 : ℚ),(526794333331/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2942354711897/10000000000000 : ℚ),(1471177355949/5000000000000 : ℚ)⟩, ⟨(3751663495673/10000000000000 : ℚ),(1875831747837/5000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-34835799983793/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (90780794216453/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17821324788098247/60605000000000000 : ℚ), (-478685505037721/1103000000000000 : ℚ), (-519915421782561/920000000000000 : ℚ)]
          pairSlope := ![(108322403482271/118369140625000 : ℚ), (39766024821081/34468750000000 : ℚ), (985069666111/718750000000 : ℚ)]
          pairLower := ![(1117/2624 : ℚ), (83/160 : ℚ), (719/1280 : ℚ)]
          pairUpper := ![(895/1408 : ℚ), (217/312 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(622067856853/2500000000000 : ℚ),(2488271427413/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4126399737111/10000000000000 : ℚ),(515799967139/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(954983112177/10000000000000 : ℚ),(477491556089/5000000000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(2047279001643/10000000000000 : ℚ),(511819750411/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(575288962949/2000000000000 : ℚ),(1438222407373/5000000000000 : ℚ)⟩, ⟨(3684165527169/10000000000000 : ℚ),(368416552717/1000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩] }
      )
      (.split 0 (3/16 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-113297521446829/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (270332127466857/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-176383237705683163/418170000000000000 : ℚ), (-694967263511/1200000000000 : ℚ), (-15606804849442397/23027500000000000 : ℚ)]
            pairSlope := ![(3740123430293657/3266953125000000 : ℚ), (25069817420219/18125000000000 : ℚ), (55266419924429/35980468750000 : ℚ)]
            pairLower := ![(10661/20864 : ℚ), (29/48 : ℚ), (1591/2560 : ℚ)]
            pairUpper := ![(61/88 : ℚ), (29/39 : ℚ), (493/608 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(416535005319/1250000000000 : ℚ),(3332280042553/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1001230101729/2000000000000 : ℚ),(2503075254323/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1631852860547/10000000000000 : ℚ),(407963215137/2500000000000 : ℚ)⟩, ⟨(2565211944147/10000000000000 : ℚ),(641302986037/2500000000000 : ℚ)⟩, ⟨(138430434817/500000000000 : ℚ),(2768608696341/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(929452817799/2500000000000 : ℚ),(3717811271197/10000000000000 : ℚ)⟩, ⟨(449365943801/1000000000000 : ℚ),(4493659438011/10000000000000 : ℚ)⟩, ⟨(5677367639731/10000000000000 : ℚ),(1419341909933/2500000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-45712124644547/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (107916651846267/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-184414634379397/435593750000000 : ℚ), (-8768191675727/15000000000000 : ℚ), (-6320370180093817/9211000000000000 : ℚ)]
            pairSlope := ![(154820418823081/136123046875000 : ℚ), (6260136964783/4531250000000 : ℚ), (55377765784637/35980468750000 : ℚ)]
            pairLower := ![(10661/20864 : ℚ), (29/48 : ℚ), (1591/2560 : ℚ)]
            pairUpper := ![(61/88 : ℚ), (29/39 : ℚ), (493/608 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3265151760323/10000000000000 : ℚ),(816287940081/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(613162794581/1250000000000 : ℚ),(4905302356649/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1577978259943/10000000000000 : ℚ),(197247282493/1250000000000 : ℚ)⟩, ⟨(100055526769/400000000000 : ℚ),(1250694084613/5000000000000 : ℚ)⟩, ⟨(1351770902313/5000000000000 : ℚ),(2703541804627/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3650309577151/10000000000000 : ℚ),(57036087143/156250000000 : ℚ)⟩, ⟨(4427584158389/10000000000000 : ℚ),(442758415839/1000000000000 : ℚ)⟩, ⟨(5618161056449/10000000000000 : ℚ),(112363221129/200000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-109182953569717/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (52821690792021/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8311650681648731/20530000000000000 : ℚ), (-3825971873829267/7250000000000000 : ℚ), (-20540864519321/30000000000000 : ℚ)]
            pairSlope := ![(447194900930789/400976562500000 : ℚ), (29549740819791/22656250000000 : ℚ), (115896638789/75000000000 : ℚ)]
            pairLower := ![(2645/5248 : ℚ), (187/320 : ℚ), (5/8 : ℚ)]
            pairUpper := ![(15/22 : ℚ), (61/85 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(802815835071/2500000000000 : ℚ),(642252668057/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4890897295557/10000000000000 : ℚ),(2445448647779/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(786205358233/5000000000000 : ℚ),(1572410716467/10000000000000 : ℚ)⟩, ⟨(2344592633753/10000000000000 : ℚ),(1172296316877/5000000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(111110520717/312500000000 : ℚ),(711107332589/2000000000000 : ℚ)⟩, ⟨(510351585247/1250000000000 : ℚ),(4082812681977/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-44021853687529/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (105359958978109/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8336095413261519/20530000000000000 : ℚ), (-3855027023664809/7250000000000000 : ℚ), (-6933353016833/10000000000000 : ℚ)]
            pairSlope := ![(443929038316269/400976562500000 : ℚ), (3683025374429/2832031250000 : ℚ), (483958013437/312500000000 : ℚ)]
            pairLower := ![(2645/5248 : ℚ), (187/320 : ℚ), (5/8 : ℚ)]
            pairUpper := ![(15/22 : ℚ), (61/85 : ℚ), (13/16 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(393052265067/1250000000000 : ℚ),(3144418120537/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4789089044459/10000000000000 : ℚ),(239454452223/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(30389082151/200000000000 : ℚ),(1519454107551/10000000000000 : ℚ)⟩, ⟨(228245370549/1000000000000 : ℚ),(2282453705491/10000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(872024323247/2500000000000 : ℚ),(3488097292989/10000000000000 : ℚ)⟩, ⟨(2007821058493/5000000000000 : ℚ),(4015642116987/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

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
      (∀ i, u i ∈ Set.Icc ((![0,3/4,1/8,0] : Fin 4 → ℝ) i) ((![1/4,1,1/2,1/2] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,3/4,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/4,1,1/2,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,3/4,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/4,1,1/2,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart025
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,3/4,1/8,0] : Fin 4 → ℝ) i) ((![1/4,1,1/2,1/2] : Fin 4 → ℝ) i)) →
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
  exact HlawkaHalfFarEta12CoverPart025.checkedPacket

#print axioms solution
