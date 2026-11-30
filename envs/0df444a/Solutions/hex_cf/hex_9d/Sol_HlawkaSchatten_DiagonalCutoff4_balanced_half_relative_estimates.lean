-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:56:13.290793+00:00
-- url     : https://prove2.me/submissions/7421d057-a779-4440-9b70-25f2a2106e5e

import Theorems.hex_0d.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_balanced_half_relative_estimates_bundle_000
import Theorems.hex_72.hex_3a.Thm_HlawkaSchatten_DiagonalCutoff4_balanced_half_relative_estimates_bundle_001
import Theorems.hex_5c.hex_47.Thm_HlawkaSchatten_DiagonalCutoff4_balanced_half_relative_estimates_bundle_002
import Theorems.hex_8d.hex_d5.Thm_HlawkaSchatten_DiagonalCutoff4_balanced_half_relative_estimates_bundle_003
import Theorems.hex_70.hex_96.Thm_HlawkaSchatten_DiagonalCutoff4_balanced_half_relative_estimates_bundle_004
import Theorems.hex_80.hex_46.Thm_HlawkaSchatten_DiagonalCutoff4_balanced_half_relative_estimates_bundle_005
import Theorems.hex_94.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_balanced_half_relative_estimates_bundle_006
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators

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
open MeasureTheory Set
open scoped Interval

namespace HlawkaDualHalfHinge

set_option autoImplicit false

noncomputable def hinge (x : ℝ) : ℝ := max 0 x

theorem hinge_hlawka (x y z : ℝ) :
    hinge (x+y)+hinge (x+z)+hinge (y+z)≤hinge x+hinge y+hinge z+hinge (x+y+z) := by
  simp only [hinge,max_def]
  split_ifs <;> linarith

noncomputable def kernel (p m x t : ℝ) : ℝ :=
  (hinge (x-m*t)+hinge (-x-m*t))*(p*(p-1)*t^(p-2))

theorem kernel_hlawka {p m n k x y z t : ℝ} (hp : 2<p) (ht : 0≤t) :
    kernel p (m+n) (x+y) t+kernel p (m+k) (x+z) t+kernel p (n+k) (y+z) t≤
      kernel p m x t+kernel p n y t+kernel p k z t+kernel p (m+n+k) (x+y+z) t := by
  have pos := hinge_hlawka (x-m*t) (y-n*t) (z-k*t)
  have neg := hinge_hlawka (-x-m*t) (-y-n*t) (-z-k*t)
  have weight : 0≤p*(p-1)*t^(p-2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg ht _)
  have h := mul_le_mul_of_nonneg_right (add_le_add pos neg) weight
  rw [show x-m*t+(y-n*t)+(z-k*t)=x+y+z-(m+n+k)*t by ring,
    show -x-m*t+(-y-n*t)+(-z-k*t)=-(x+y+z)-(m+n+k)*t by ring,
    show x-m*t+(y-n*t)=x+y-(m+n)*t by ring,
    show x-m*t+(z-k*t)=x+z-(m+k)*t by ring,
    show y-n*t+(z-k*t)=y+z-(n+k)*t by ring,
    show -x-m*t+(-y-n*t)=-(x+y)-(m+n)*t by ring,
    show -x-m*t+(-z-k*t)=-(x+z)-(m+k)*t by ring,
    show -y-n*t+(-z-k*t)=-(y+z)-(n+k)*t by ring] at h
  unfold kernel
  ring_nf at h ⊢
  linarith only [h]

private theorem continuous_kernel {p : ℝ} (hp : 2<p) (m x : ℝ) : Continuous (kernel p m x) := by
  unfold kernel hinge
  have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
  fun_prop

theorem integral_hinge {p v M : ℝ} (hp : 2≤p) (hv : 0≤v) (hM : v≤M) :
    (∫ t in (0:ℝ)..M, hinge (v-t)*(p*(p-1)*t^(p-2)))=v^p := by
  let F (t : ℝ) := p*v*t^(p-1)-(p-1)*t^p
  let D (t : ℝ) := (v-t)*(p*(p-1)*t^(p-2))
  have hDeriv (t : ℝ) (ht : 0≤t) : HasDerivAt F (D t) t := by
    have d1 := Real.hasDerivAt_rpow_const (x := t) (p := p-1) (Or.inr (by linarith))
    have d2 := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inr (by linarith))
    have d := (d1.const_mul (p*v)).sub (d2.const_mul (p-1))
    rw [show p-1-1=p-2 by ring] at d
    have factor : t^(p-1)=t*t^(p-2) := calc
      _ = t^((1:ℝ)+(p-2)) := by congr 1; ring
      _ = t^(1:ℝ)*t^(p-2) := Real.rpow_add_of_nonneg ht zero_le_one (by linarith)
      _ = _ := by rw [Real.rpow_one]
    rw [factor] at d
    convert d using 1 <;> first | rfl | (dsimp only [D]; ring)
  have hCont : Continuous (fun t : ℝ ↦ hinge (v-t)*(p*(p-1)*t^(p-2))) := by
    unfold hinge
    have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
      continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
    fun_prop
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := D) (a := (0:ℝ)) (b := v)
    (fun t ht ↦ hDeriv t (by rw [uIcc_of_le hv] at ht; exact ht.1)) (by
      unfold D
      have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
        continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
      exact (show Continuous (fun t : ℝ ↦ (v-t)*(p*(p-1)*t^(p-2))) by fun_prop).intervalIntegrable ..)
  have low : (∫ t in (0:ℝ)..v, hinge (v-t)*(p*(p-1)*t^(p-2)))=∫ t in (0:ℝ)..v,D t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hv] at ht
    simp [D,hinge,max_eq_right (sub_nonneg.mpr ht.2)]
  have high : (∫ t in v..M, hinge (v-t)*(p*(p-1)*t^(p-2)))=0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hM] at ht
    simp [hinge,max_eq_left (sub_nonpos.mpr ht.1)]
  have F0 : F 0=0 := by
    simp [F,Real.zero_rpow (by linarith : p-1≠0),Real.zero_rpow (by linarith : p≠0)]
  have Fv : F v=v^p := by
    rcases hv.eq_or_lt with h | h
    · simpa only [← h,Real.zero_rpow (by linarith : p≠0)] using F0
    · have factor : v*v^(p-1)=v^p := calc
        _ = v^(1:ℝ)*v^(p-1) := by rw [Real.rpow_one]
        _ = v^((1:ℝ)+(p-1)) := (Real.rpow_add h _ _).symm
        _ = _ := by congr 1; ring
      unfold F
      rw [mul_assoc,factor]
      ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable 0 v)
    (hCont.intervalIntegrable v M),low,high,hInt,F0,Fv]
  ring

private theorem hinge_mul {a b : ℝ} (ha : 0≤a) : hinge (a*b)=a*hinge b := by
  rcases le_or_gt 0 b with hb | hb
  · simp [hinge,max_eq_right hb,max_eq_right (mul_nonneg ha hb)]
  · simp [hinge,max_eq_left hb.le,max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hb.le)]

private theorem kernel_value {p m x t : ℝ} (hm : 0<m) (ht : 0≤t) :
    kernel p m x t=m*(hinge (|x/m|-t)*(p*(p-1)*t^(p-2))) := by
  unfold kernel
  suffices h : hinge (x-m*t)+hinge (-x-m*t)=m*hinge (|x/m|-t) by rw [h]; ring
  rcases le_or_gt 0 x with hx | hx
  · have hInactive : hinge (-x-m*t)=0 := by
      unfold hinge
      have hMul := mul_nonneg hm.le ht
      exact max_eq_left (by linarith)
    rw [hInactive,add_zero,abs_of_nonneg (div_nonneg hx hm.le),← hinge_mul hm.le]
    congr 1
    field_simp [hm.ne']
  · have hInactive : hinge (x-m*t)=0 := by
      unfold hinge
      have hMul := mul_nonneg hm.le ht
      exact max_eq_left (by linarith)
    rw [hInactive,zero_add,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx.le hm.le),← hinge_mul hm.le]
    congr 1
    field_simp [hm.ne']

private theorem integral_kernel {p m x M : ℝ} (hp : 2<p) (hm : 0<m) (hM : |x/m|≤M) :
    (∫ t in (0:ℝ)..M,kernel p m x t)=m*|x/m|^p := by
  have zeroM := (abs_nonneg (x/m)).trans hM
  calc
    _ = ∫ t in (0:ℝ)..M,m*(hinge (|x/m|-t)*(p*(p-1)*t^(p-2))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zeroM] at ht
      exact kernel_value hm ht.1
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_hinge hp.le (abs_nonneg (x/m)) hM]

theorem paired_perspective {p m n k x y z : ℝ} (hp : 2<p) (hm : 0<m) (hn : 0<n) (hk : 0<k) :
    (m+n)*|(x+y)/(m+n)|^p+(m+k)*|(x+z)/(m+k)|^p+(n+k)*|(y+z)/(n+k)|^p≤
      m*|x/m|^p+n*|y/n|^p+k*|z/k|^p+(m+n+k)*|(x+y+z)/(m+n+k)|^p := by
  let M := |x/m|+|y/n|+|z/k|+|(x+y)/(m+n)|+|(x+z)/(m+k)|+|(y+z)/(n+k)|+|(x+y+z)/(m+n+k)|
  have hBounds : |x/m|≤M ∧ |y/n|≤M ∧ |z/k|≤M ∧ |(x+y)/(m+n)|≤M ∧
      |(x+z)/(m+k)|≤M ∧ |(y+z)/(n+k)|≤M ∧ |(x+y+z)/(m+n+k)|≤M := by
    dsimp [M]
    have a := abs_nonneg (x/m)
    have b := abs_nonneg (y/n)
    have c := abs_nonneg (z/k)
    have d := abs_nonneg ((x+y)/(m+n))
    have e := abs_nonneg ((x+z)/(m+k))
    have f := abs_nonneg ((y+z)/(n+k))
    have g := abs_nonneg ((x+y+z)/(m+n+k))
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d,e,f,g]
  obtain ⟨hA,hB,hC,hD,hE,hF,hG⟩ := hBounds
  have hM := (abs_nonneg (x/m)).trans hA
  have a := (continuous_kernel hp m x).intervalIntegrable (μ := volume) 0 M
  have b := (continuous_kernel hp n y).intervalIntegrable (μ := volume) 0 M
  have c := (continuous_kernel hp k z).intervalIntegrable (μ := volume) 0 M
  have d := (continuous_kernel hp (m+n) (x+y)).intervalIntegrable (μ := volume) 0 M
  have e := (continuous_kernel hp (m+k) (x+z)).intervalIntegrable (μ := volume) 0 M
  have f := (continuous_kernel hp (n+k) (y+z)).intervalIntegrable (μ := volume) 0 M
  have g := (continuous_kernel hp (m+n+k) (x+y+z)).intervalIntegrable (μ := volume) 0 M
  have h := intervalIntegral.integral_mono_on hM ((d.add e).add f) (((a.add b).add c).add g)
    (fun t ht ↦ kernel_hlawka hp ht.1)
  rw [intervalIntegral.integral_add (d.add e) f, intervalIntegral.integral_add d e,
    intervalIntegral.integral_add ((a.add b).add c) g, intervalIntegral.integral_add (a.add b) c,
    intervalIntegral.integral_add a b, integral_kernel hp hm hA, integral_kernel hp hn hB,
    integral_kernel hp hk hC, integral_kernel hp (add_pos hm hn) hD,
    integral_kernel hp (add_pos hm hk) hE, integral_kernel hp (add_pos hn hk) hF,
    integral_kernel hp (add_pos (add_pos hm hn) hk) hG] at h
  exact h

private theorem as_power_moment (p m x : ℝ) (hm : 0<m) :
    m*|x/m|^p=m^(1-p)*|x|^p := by
  rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le,
    Real.rpow_sub hm,Real.rpow_one]
  ring

theorem half_face {p w₁ w₂ w₃ f₀ f₁ f₂ f₃ : ℝ} (hp : 2<p)
    (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₁+w₂+w₃=1/2) (hSum : f₀+f₁+f₂+f₃=0) :
    (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p≤
      (1/2:ℝ)^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  have h := paired_perspective hp hw₁ hw₂ hw₃ (x := f₁) (y := f₂) (z := f₃)
  rw [as_power_moment _ _ _ (add_pos hw₁ hw₂),as_power_moment _ _ _ (add_pos hw₁ hw₃),
    as_power_moment _ _ _ (add_pos hw₂ hw₃),as_power_moment _ _ _ hw₁,
    as_power_moment _ _ _ hw₂,as_power_moment _ _ _ hw₃,
    as_power_moment _ _ _ (add_pos (add_pos hw₁ hw₂) hw₃),hMass,
    show f₁+f₂+f₃=-f₀ by linarith only [hSum],
    show f₁+f₂=-(f₀+f₃) by linarith only [hSum],
    show f₁+f₃=-(f₀+f₂) by linarith only [hSum],
    show f₂+f₃=-(f₀+f₁) by linarith only [hSum] ] at h
  simp only [abs_neg] at h
  linarith only [h]

theorem paired_light_budget {p w₀ w₁ w₂ w₃ f₀ f₁ f₂ f₃ : ℝ} (hp : 2<p)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2) (hSum : f₀+f₁+f₂+f₃=0) :
    (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p≤
      w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  have h := paired_perspective hp hw₁ hw₂ hw₃ (x := f₁) (y := f₂) (z := f₃)
  rw [as_power_moment _ _ _ (add_pos hw₁ hw₂),as_power_moment _ _ _ (add_pos hw₁ hw₃),
    as_power_moment _ _ _ (add_pos hw₂ hw₃),as_power_moment _ _ _ hw₁,
    as_power_moment _ _ _ hw₂,as_power_moment _ _ _ hw₃,
    as_power_moment _ _ _ (add_pos (add_pos hw₁ hw₂) hw₃),
    show f₁+f₂+f₃=-f₀ by linarith only [hSum],
    show f₁+f₂=-(f₀+f₃) by linarith only [hSum],
    show f₁+f₃=-(f₀+f₂) by linarith only [hSum],
    show f₂+f₃=-(f₀+f₁) by linarith only [hSum] ] at h
  simp only [abs_neg] at h
  have hWeight := Real.rpow_le_rpow_of_nonpos hw₀
    (show w₀≤w₁+w₂+w₃ by linarith only [hMass,hHalf]) (show 1-p≤0 by linarith)
  have hCompare := mul_le_mul_of_nonneg_right hWeight (Real.rpow_nonneg (abs_nonneg f₀) p)
  linarith only [h,hCompare]

theorem paired_light_mass {w₀ w₁ w₂ w₃ : ℝ} (hMass : w₀+w₁+w₂+w₃=1) :
    (w₂+w₃)+(w₁+w₃)+(w₁+w₂)=2*(1-w₀) := by
  linarith only [hMass]


end HlawkaDualHalfHinge
end

section
open MeasureTheory Set HlawkaDualHalfHinge
open scoped BigOperators Interval

namespace HlawkaDualHalfNearEqual

set_option autoImplicit false

private noncomputable def bandWeight (p t : ℝ) : ℝ := p*(p-1)*t^(p-2)

private theorem bandWeight_continuous {p : ℝ} (hp : 2≤p) : Continuous (bandWeight p) := by
  have pow : Continuous (fun t : ℝ ↦ t^(p-2)) := continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
  exact continuous_const.mul pow

private theorem hinge_contrast_continuous (v k : Fin 7 → ℝ) :
    Continuous (fun t ↦ ∑ i, k i * hinge (v i-t)) := by
  apply continuous_finsetSum
  intro i _
  unfold hinge
  fun_prop

private theorem hinge_contrast_integral {p : ℝ} (hp : 2≤p) (v k : Fin 7 → ℝ)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, (∑ i, k i*hinge (v i-t))*bandWeight p t) = ∑ i, k i*(v i)^p := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · congr 1
    ext i
    rw [intervalIntegral.integral_const_mul]
    unfold bandWeight
    rw [integral_hinge hp (hv i).1 (hv i).2]
  · intro i _
    have hHinge : Continuous (fun t ↦ hinge (v i-t)) := by unfold hinge; fun_prop
    exact (continuous_const.mul (hHinge.mul (bandWeight_continuous hp))).intervalIntegrable ..

private theorem hinge_contrast_band {p l : ℝ} (hp : 2≤p) (hl : 0≤l)
    (v k : Fin 7 → ℝ) (hv : ∀ i, v i ∈ Icc l 1)
    (hzero : ∀ t, t≤l → (∑ i, k i*hinge (v i-t))=0)
    (hpos : ∀ t, 0≤∑ i, k i*hinge (v i-t)) :
    (p*(p-1)/2)*l^(p-2)*(∑ i, k i*(v i)^2) ≤ (∑ i, k i*(v i)^p) ∧
      (∑ i, k i*(v i)^p) ≤ (p*(p-1)/2)*(∑ i, k i*(v i)^2) := by
  let G : ℝ→ℝ := fun t ↦ ∑ i, k i*hinge (v i-t)
  let lo := p*(p-1)/2*l^(p-2)
  let hi := p*(p-1)/2
  have hc := hinge_contrast_continuous v k
  have hv₀ (i : Fin 7) : v i ∈ Icc (0:ℝ) 1 := ⟨hl.trans (hv i).1, (hv i).2⟩
  have realBand (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      lo*(G t*2) ≤ G t*bandWeight p t ∧ G t*bandWeight p t ≤ hi*(G t*2) := by
    by_cases h : t≤l
    · have hg : G t=0 := hzero t h
      simp [hg]
    have hlow := Real.rpow_le_rpow hl (le_of_not_ge h) (show 0≤p-2 by linarith)
    have hhigh := Real.rpow_le_rpow ht.1 ht.2 (show 0≤p-2 by linarith)
    rw [Real.one_rpow] at hhigh
    have scale : 0≤G t*(p*(p-1)) := mul_nonneg (hpos t) (mul_nonneg (by linarith) (by linarith))
    have hlo := mul_le_mul_of_nonneg_left hlow scale
    have hhi := mul_le_mul_of_nonneg_left hhigh scale
    dsimp only [lo, hi, bandWeight]
    constructor <;> nlinarith only [hlo,hhi]
  have int2 : (∫ t in (0:ℝ)..1, G t*2)=∑ i, k i*(v i)^2 := by
    have h := hinge_contrast_integral (by norm_num : (2:ℝ)≤2) v k hv₀
    simpa only [bandWeight, sub_self, Real.rpow_zero,
      show (2:ℝ)*(2-1)*1=2 by norm_num, Real.rpow_two] using h
  have gi : IntervalIntegrable (fun t ↦ G t*bandWeight p t) volume 0 1 :=
    (hc.mul (bandWeight_continuous hp)).intervalIntegrable ..
  have g2 : Continuous (fun t ↦ G t*2) := hc.mul continuous_const
  have gl : IntervalIntegrable (fun t ↦ lo*(G t*2)) volume 0 1 :=
    (continuous_const.mul g2).intervalIntegrable ..
  have gu : IntervalIntegrable (fun t ↦ hi*(G t*2)) volume 0 1 :=
    (continuous_const.mul g2).intervalIntegrable ..
  have lower := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    gl gi (fun t ht ↦ (realBand t ht).1)
  have upper := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) gi gu
    (fun t ht ↦ (realBand t ht).2)
  dsimp only [G] at int2 lower upper
  rw [intervalIntegral.integral_const_mul, int2, hinge_contrast_integral hp v k hv₀] at lower upper
  exact ⟨lower, upper⟩

private theorem hinge_smul {a x : ℝ} (ha : 0≤a) : hinge (a*x)=a*hinge x := by
  unfold hinge
  rcases le_or_gt 0 x with h | h
  · rw [max_eq_right h,max_eq_right (mul_nonneg ha h)]
  · rw [max_eq_left h.le,max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha h.le),mul_zero]

private theorem pair_mean_in {a b x y l : ℝ} (ha : 0<a) (hb : 0<b)
    (hx : x ∈ Icc l 1) (hy : y ∈ Icc l 1) : (a*x+b*y)/(a+b) ∈ Icc l 1 := by
  refine ⟨(le_div_iff₀ (add_pos ha hb)).2 ?_, (div_le_iff₀ (add_pos ha hb)).2 ?_⟩
  · have hl := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha.le) (mul_le_mul_of_nonneg_left hy.1 hb.le)
    linarith only [hl]
  · have hu := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le) (mul_le_mul_of_nonneg_left hy.2 hb.le)
    linarith only [hu]

private theorem pair_sq {a b x y : ℝ} (h : 0<a+b) :
    a*x^2+b*y^2-(a+b)*((a*x+b*y)/(a+b))^2=(a*b/(a+b))*(x-y)^2 := by
  field_simp [h.ne']
  ring

theorem relative_gap {p η a b c x y z : ℝ} (hp : 2≤p) (hη : 0<η)
    (ha : η≤a) (hb : η≤b) (hc : η≤c) (hMass : a+b+c=1)
    (hx : x ∈ Icc (1/2:ℝ) 1) (hy : y ∈ Icc (1/2:ℝ) 1) (hz : z ∈ Icc (1/2:ℝ) 1) :
    let M := a*x+b*y+c*z
    let A := a*x^p+b*y^p+c*z^p
    let B := M^p
    let P := (a+b)*((a*x+b*y)/(a+b))^p+(a+c)*((a*x+c*z)/(a+c))^p+
      (b+c)*((b*y+c*z)/(b+c))^p
    (η/(1-η))*(1/2:ℝ)^(p-2)*(A-B)≤A+B-P := by
  let M := a*x+b*y+c*z
  let X := (a*x+b*y)/(a+b)
  let Y := (a*x+c*z)/(a+c)
  let Z := (b*y+c*z)/(b+c)
  let V : Fin 7 → ℝ := ![x,y,z,M,X,Y,Z]
  let K₁ : Fin 7 → ℝ := ![a,b,c,-1,0,0,0]
  let K₂ : Fin 7 → ℝ := ![a,b,c,1,-(a+b),-(a+c),-(b+c)]
  have hA : 0<a := hη.trans_le ha
  have hB : 0<b := hη.trans_le hb
  have hC : 0<c := hη.trans_le hc
  have hη₁ : 0<1-η := by linarith only [ha,hB,hC,hMass]
  have mI : M∈Icc (1/2:ℝ) 1 := by
    dsimp only [M]
    have low := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx.1 hA.le)
      (mul_le_mul_of_nonneg_left hy.1 hB.le)) (mul_le_mul_of_nonneg_left hz.1 hC.le)
    have high := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx.2 hA.le)
      (mul_le_mul_of_nonneg_left hy.2 hB.le)) (mul_le_mul_of_nonneg_left hz.2 hC.le)
    exact ⟨by linarith only [low,hMass],by linarith only [high,hMass]⟩
  have X_I : X∈Icc (1/2:ℝ) 1 := pair_mean_in hA hB hx hy
  have Y_I : Y∈Icc (1/2:ℝ) 1 := pair_mean_in hA hC hx hz
  have Z_I : Z∈Icc (1/2:ℝ) 1 := pair_mean_in hB hC hy hz
  have hV (i : Fin 7) : V i∈Icc (1/2:ℝ) 1 := by
    fin_cases i
    exacts [hx,hy,hz,mI,X_I,Y_I,Z_I]
  have prodX : (a+b)*X=a*x+b*y := by dsimp only [X]; field_simp [show a+b≠0 by positivity]
  have prodY : (a+c)*Y=a*x+c*z := by dsimp only [Y]; field_simp [show a+c≠0 by positivity]
  have prodZ : (b+c)*Z=b*y+c*z := by dsimp only [Z]; field_simp [show b+c≠0 by positivity]
  have subMean (t : ℝ) : a*(x-t)+b*(y-t)+c*(z-t)=M-t := by
    dsimp only [M]
    nlinarith only [congrArg (fun u : ℝ ↦ t*u) hMass]
  have hinge₂ {a' X' r : ℝ} (ha' : 0≤a') : hinge (a'*(X'-r))=a'*hinge (X'-r) := hinge_smul ha'
  have pos₁ (t : ℝ) : 0≤∑ i, K₁ i*hinge (V i-t) := by
    have hxₕ := le_max_right 0 (x-t)
    have hyₕ := le_max_right 0 (y-t)
    have hzₕ := le_max_right 0 (z-t)
    have n := add_nonneg (add_nonneg (mul_nonneg hA.le (le_max_left 0 (x-t)))
      (mul_nonneg hB.le (le_max_left 0 (y-t)))) (mul_nonneg hC.le (le_max_left 0 (z-t)))
    have l := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hxₕ hA.le)
      (mul_le_mul_of_nonneg_left hyₕ hB.le)) (mul_le_mul_of_nonneg_left hzₕ hC.le)
    rw [subMean t] at l
    have j := max_le n l
    simp [Fin.sum_univ_succ,V,K₁,hinge]
    linarith only [j]
  have pos₂ (t : ℝ) : 0≤∑ i, K₂ i*hinge (V i-t) := by
    have h := hinge_hlawka (a*(x-t)) (b*(y-t)) (c*(z-t))
    rw [subMean t,
      show a*(x-t)+b*(y-t)=(a+b)*(X-t) by nlinarith only [prodX],
      show a*(x-t)+c*(z-t)=(a+c)*(Y-t) by nlinarith only [prodY],
      show b*(y-t)+c*(z-t)=(b+c)*(Z-t) by nlinarith only [prodZ],
      hinge₂ (add_nonneg hA.le hB.le),hinge₂ (add_nonneg hA.le hC.le),hinge₂ (add_nonneg hB.le hC.le),
      hinge₂ hA.le,hinge₂ hB.le,hinge₂ hC.le] at h
    simp [Fin.sum_univ_succ,V,K₂]
    linarith only [h]
  have hBelow {v t : ℝ} (hv : v∈Icc (1/2:ℝ) 1) (ht : t≤1/2) : hinge (v-t)=v-t :=
    max_eq_right (sub_nonneg.mpr (ht.trans hv.1))
  have zero₁ (t : ℝ) (ht : t≤1/2) : (∑ i, K₁ i*hinge (V i-t))=0 := by
    simp [Fin.sum_univ_succ,V,K₁,hBelow hx ht,hBelow hy ht,hBelow hz ht,hBelow mI ht]
    linarith only [subMean t]
  have zero₂ (t : ℝ) (ht : t≤1/2) : (∑ i, K₂ i*hinge (V i-t))=0 := by
    simp [Fin.sum_univ_succ,V,K₂,hBelow hx ht,hBelow hy ht,hBelow hz ht,hBelow mI ht,
      hBelow X_I ht,hBelow Y_I ht,hBelow Z_I ht]
    dsimp only [M]
    nlinarith only [prodX,prodY,prodZ,congrArg (fun u : ℝ ↦ t*u) hMass]
  have vPower := (hinge_contrast_band hp (by norm_num) V K₁ hV zero₁ pos₁).2
  have jPower := (hinge_contrast_band hp (by norm_num) V K₂ hV zero₂ pos₂).1
  simp [Fin.sum_univ_succ, V, K₁, K₂] at vPower jPower
  rw [show (2:ℝ)⁻¹=1/2 by norm_num] at jPower
  have var : a*x^2+b*y^2+c*z^2-M^2=a*b*(x-y)^2+a*c*(x-z)^2+b*c*(y-z)^2 := by
    have fact := congrArg (fun u : ℝ ↦ u*(a*x^2+b*y^2+c*z^2)) hMass
    dsimp only [M]
    nlinarith only [fact]
  have stronger {a' b' c' : ℝ} (ha' : 0<a') (hb' : 0<b') (hc' : η≤c') (hM' : a'+b'+c'=1) :
      η/(1-η)*(a'*b')≤a'*b'/(a'+b')-a'*b' := by
    have sum := add_pos ha' hb'
    have heq : a'*b'/(a'+b')-a'*b'=a'*b'*(c'/(a'+b')) := calc
      _ = a'*b'*((1-(a'+b'))/(a'+b')) := by field_simp [sum.ne'] <;> ring
      _ = _ := by rw [show 1-(a'+b')=c' by linarith only [hM'] ]
    have hu : a'+b'≤1-η := by linarith only [hc',hM']
    rw [heq,mul_comm (η/(1-η))]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (hη.le.trans hc') hc' sum hu) (mul_nonneg ha'.le hb'.le)
  have sX := mul_le_mul_of_nonneg_right (stronger hA hB hc hMass) (sq_nonneg (x-y))
  have sY := mul_le_mul_of_nonneg_right (stronger hA hC hb (by linarith only [hMass])) (sq_nonneg (x-z))
  have sZ := mul_le_mul_of_nonneg_right (stronger hB hC ha (by linarith only [hMass])) (sq_nonneg (y-z))
  have jLower : η/(1-η)*(a*x^2+b*y^2+c*z^2-M^2)≤
      a*x^2+b*y^2+c*z^2+M^2-((a+b)*X^2+(a+c)*Y^2+(b+c)*Z^2) := by
    have pX := pair_sq (x:=x) (y:=y) (add_pos hA hB)
    have pY := pair_sq (x:=x) (y:=z) (add_pos hA hC)
    have pZ := pair_sq (x:=y) (y:=z) (add_pos hB hC)
    change a*x^2+b*y^2-(a+b)*X^2=(a*b/(a+b))*(x-y)^2 at pX
    change a*x^2+c*z^2-(a+c)*Y^2=(a*c/(a+c))*(x-z)^2 at pY
    change b*y^2+c*z^2-(b+c)*Z^2=(b*c/(b+c))*(y-z)^2 at pZ
    rw [var]
    nlinarith only [pX,pY,pZ,var,sX,sY,sZ]
  have t₁ := mul_le_mul_of_nonneg_left vPower (mul_nonneg (div_nonneg hη.le hη₁.le)
    (Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/2) (p-2)))
  have coeff : 0≤p*(p-1)/2*(1/2:ℝ)^(p-2) := mul_nonneg
    (div_nonneg (mul_nonneg (by linarith only [hp]) (by linarith only [hp])) (by norm_num))
    (Real.rpow_nonneg (by norm_num) _)
  have t₂ := mul_le_mul_of_nonneg_left jLower coeff
  change η/(1-η)*(1/2:ℝ)^(p-2)*(a*x^p+b*y^p+c*z^p-M^p)≤
      a*x^p+b*y^p+c*z^p+M^p-((a+b)*X^p+(a+c)*Y^p+(b+c)*Z^p)
  nlinarith only [t₁,t₂,jPower]


theorem gap_bound {p η reserve a b c x y z : ℝ} (hp : 2≤p) (hη : 0<η)
    (ha : η≤a) (hb : η≤b) (hc : η≤c) (hMass : a+b+c=1)
    (hx : x ∈ Icc (1/2:ℝ) 1) (hy : y ∈ Icc (1/2:ℝ) 1) (hz : z ∈ Icc (1/2:ℝ) 1)
    (hReserve : reserve≤(η/(1-η))*(1/2:ℝ)^(p-2)) :
    let M := a*x+b*y+c*z
    let A := a*x^p+b*y^p+c*z^p
    let B := M^p
    let P := (a+b)*((a*x+b*y)/(a+b))^p+(a+c)*((a*x+c*z)/(a+c))^p+
      (b+c)*((b*y+c*z)/(b+c))^p
    B≤A ∧ P≤(1-reserve)*A+(1+reserve)*B := by
  intro M A B P
  have hA := hη.le.trans ha
  have hB := hη.le.trans hb
  have hC := hη.le.trans hc
  have hAB : 0<a+b := add_pos (hη.trans_le ha) (hη.trans_le hb)
  have eq₁ : a+b+c=1 := hMass
  have eq₂ : a/(a+b)+b/(a+b)=1 := by field_simp [hAB.ne']
  have hx₀ : x∈Ici (0:ℝ) := by exact (by norm_num : (0:ℝ)≤1/2).trans hx.1
  have hy₀ : y∈Ici (0:ℝ) := by exact (by norm_num : (0:ℝ)≤1/2).trans hy.1
  have hz₀ : z∈Ici (0:ℝ) := by exact (by norm_num : (0:ℝ)≤1/2).trans hz.1
  have hab₀ : (a*x+b*y)/(a+b)∈Ici (0:ℝ) := div_nonneg
    (add_nonneg (mul_nonneg hA hx₀) (mul_nonneg hB hy₀)) hAB.le
  have power := convexOn_rpow (show 1≤p by linarith only [hp])
  have ab := power.2 hx₀ hy₀ (div_nonneg hA hAB.le) (div_nonneg hB hAB.le) eq₂
  have abc := power.2 hab₀ hz₀ hAB.le hC eq₁
  simp only [smul_eq_mul] at ab abc
  rw [show a/(a+b)*x+b/(a+b)*y=(a*x+b*y)/(a+b) by ring] at ab
  have multiply := mul_le_mul_of_nonneg_left ab hAB.le
  have abx : (a+b)*((a*x+b*y)/(a+b))=a*x+b*y := by field_simp [hAB.ne']
  have abp : (a+b)*(a/(a+b)*x^p+b/(a+b)*y^p)=a*x^p+b*y^p := by
    field_simp [hAB.ne'] <;> ring
  rw [abp] at multiply
  rw [abx] at abc
  have avg : B≤A := by dsimp only [A,B,M]; linarith only [multiply,abc]
  have g := relative_gap hp hη ha hb hc hMass hx hy hz
  change (η/(1-η))*(1/2:ℝ)^(p-2)*(A-B)≤A+B-P at g
  have step := mul_le_mul_of_nonneg_right hReserve (sub_nonneg.mpr avg)
  exact ⟨avg,by nlinarith only [g,step]⟩


end HlawkaDualHalfNearEqual
end

section
open Set HlawkaDualHalfFar
open scoped BigOperators

namespace HlawkaDualHalfAllRays

set_option autoImplicit false

noncomputable def rows (p a b d x y z : ℝ) : ℝ := a*|x|^p+b*|y|^p+d*|z|^p

noncomputable def meanPower (p a b d x y z : ℝ) : ℝ := |a*x+b*y+d*z|^p

noncomputable def pairs (p a b d x y z : ℝ) : ℝ :=
  perspective p (a+b) (a*x+b*y)+perspective p (a+d) (a*x+d*z)+perspective p (b+d) (b*y+d*z)

def RelativeBound (p reserve a b d x y z : ℝ) : Prop :=
  pairs p a b d x y z≤(1-reserve)*rows p a b d x y z+(1+reserve)*meanPower p a b d x y z

def FarAt (p η reserve : ℝ) : Prop :=
  ∀ u : Fin 4 → ℝ, (∀ i, u i∈Icc (![0,0,-1,0] i) (![1,1,1/2,1] i)) → 0≤cubeGap p η reserve u

private theorem swap_first {p reserve a b d x y z : ℝ} :
    RelativeBound p reserve b a d y x z ↔ RelativeBound p reserve a b d x y z := by
  unfold RelativeBound rows meanPower pairs
  rw [show b+a=a+b by ring,show b*y+a*x=a*x+b*y by ring]
  apply Eq.to_iff
  ac_rfl

private theorem swap_last {p reserve a b d x y z : ℝ} :
    RelativeBound p reserve a d b x z y ↔ RelativeBound p reserve a b d x y z := by
  unfold RelativeBound rows meanPower pairs
  rw [show d+b=b+d by ring,show d*z+b*y=b*y+d*z by ring,
    show a*x+d*z+b*y=a*x+b*y+d*z by ring]
  apply Eq.to_iff
  ac_rfl

private theorem masses_in_chart {η a b d : ℝ} (hη : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1) :
    ∃ r s : ℝ, r∈Icc 0 1 ∧ s∈Icc 0 1 ∧
      (η+(1-3*η)*r=a) ∧ (η+(1-3*η)*(1-r)*s=b) ∧
      (η+(1-3*η)*(1-r)*(1-s)=d) := by
  let r := (a-η)/(1-3*η)
  let rem := b+d-2*η
  have den : 0<1-3*η := by linarith only [hη]
  have rem₀ : 0≤rem := by dsimp only [rem]; linarith only [hb,hd]
  have hr : r∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr ha) den.le,
    (div_le_one den).2 (by linarith only [mass,hb,hd])⟩
  have rEq : (1-3*η)*r=a-η := by dsimp only [r]; field_simp [den.ne']
  have remEq : (1-3*η)*(1-r)=rem := by dsimp only [rem]; nlinarith only [rEq,mass]
  by_cases h : rem=0
  · have bb : b=η := by dsimp only [rem] at h; linarith only [h,hb,hd]
    have dd : d=η := by dsimp only [rem] at h; linarith only [h,hb,hd]
    refine ⟨r,0,hr,by norm_num,by linarith only [rEq],?_,?_⟩
    · simp [bb]
    · rw [remEq,h,dd]; ring
  · have remP : 0<rem := lt_of_le_of_ne rem₀ (Ne.symm h)
    let s := (b-η)/rem
    have hs : s∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hb) rem₀,
      (div_le_one remP).2 (by dsimp only [rem]; linarith only [hd])⟩
    have bEq : rem*s=b-η := by dsimp only [s]; field_simp [h]
    refine ⟨r,s,hr,hs,by linarith only [rEq],?_,?_⟩
    · rw [remEq,bEq]; ring
    · rw [remEq]; dsimp only [rem] at *; nlinarith only [bEq]

private theorem half_far {p η reserve a b d x y : ℝ}
    (hη : η<1/3)
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (ma : η≤a) (mb : η≤b) (md : η≤d)
    (mass : a+b+d=1) (hx : -1≤x) (hxy : x≤y) (hy : y≤1) (hFar : x≤1/2)
    (covered : FarAt p η reserve) :
    RelativeBound p reserve a b d x y 1 := by
  obtain ⟨r,s,hr,hs,ra,rb,rd⟩ := masses_in_chart hη ma mb md mass
  let t := (y-x)/(1-x)
  have den : 0<1-x := by linarith only [hFar]
  have ht : t∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hxy) den.le,
    (div_le_one den).2 (by linarith only [hy])⟩
  have ray_eq : x+(1-x)*t=y := by dsimp only [t]; field_simp [den.ne']; ring
  let u : Fin 4→ℝ := ![r,s,x,t]
  have hU (i : Fin 4) : u i∈Icc (![0,0,-1,0] i) (![1,1,1/2,1] i) := by
    fin_cases i
    exacts [hr,hs,⟨hx,hFar⟩,ht]
  have m0 : lightMass η u 0=a := ra
  have m1 : lightMass η u 1=b := rb
  have m2 : lightMass η u 2=d := rd
  have x0 : ray u 0=x := rfl
  have x1 : ray u 1=y := ray_eq
  have x2 : ray u 2=1 := rfl
  have v0 : lightValue η u 0=a*x := by simp only [lightValue,m0,x0]
  have v1 : lightValue η u 1=b*y := by simp only [lightValue,m1,x1]
  have v2 : lightValue η u 2=d*1 := by simp only [lightValue,m2,x2]
  have gate := covered u hU
  have g : cubeGap p η reserve u =
      (1-reserve)*rows p a b d x y 1+(1+reserve)*meanPower p a b d x y 1-pairs p a b d x y 1 := by
    unfold cubeGap cubePositiveMass cubePositiveValue cubePairMass cubePairValue
    simp [Fin.sum_univ_three, Fin.sum_univ_four, relativeCoeff, positiveProfile, pairedProfile,
      m0,m1,m2,v0,v1,v2,rows,meanPower,pairs]
    have k0 : perspective p a (a*x)=a*|x|^p := by
      unfold perspective
      rw [show a*x/a=x by field_simp [ha.ne'] ]
    have k1 : perspective p b (b*y)=b*|y|^p := by
      unfold perspective
      rw [show b*y/b=y by field_simp [hb.ne'] ]
    have k2 : perspective p d d=d := by
      unfold perspective
      rw [div_self hd.ne',abs_one,Real.one_rpow,mul_one]
    rw [k0,k1,k2]
    unfold perspective
    simp only [div_one,one_mul]
    ring
  rw [g] at gate
  exact sub_nonneg.mp gate

private theorem normalized_ordered {p η reserve a b d x y : ℝ}
    (hp : 2≤p) (hη : 0<η) (hη₁ : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1)
    (hx : -1≤x) (hxy : x≤y) (hy : y≤1)
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : FarAt p η reserve) :
    RelativeBound p reserve a b d x y 1 := by
  have a₀ := hη.trans_le ha
  have b₀ := hη.trans_le hb
  have d₀ := hη.trans_le hd
  by_cases h : x≤1/2
  · exact half_far hη₁ a₀ b₀ d₀ ha hb hd mass hx hxy hy h covered
  have hx' : x∈Icc (1/2:ℝ) 1 := ⟨(lt_of_not_ge h).le,hxy.trans hy⟩
  have hy' : y∈Icc (1/2:ℝ) 1 := ⟨hx'.1.trans hxy,hy⟩
  have hNear := (HlawkaDualHalfNearEqual.gap_bound hp hη ha hb hd mass
    hx' hy' (by norm_num : (1:ℝ)∈Icc (1/2) 1) hReserve).2
  have x₀ : 0≤x := by linarith only [hx'.1]
  have y₀ : 0≤y := by linarith only [hy'.1]
  have m₀ : 0≤a*x+b*y+d*1 := by positivity
  have n01 : 0≤(a*x+b*y)/(a+b) := by positivity
  have n02 : 0≤(a*x+d*1)/(a+d) := by positivity
  have n12 : 0≤(b*y+d*1)/(b+d) := by positivity
  simpa only [RelativeBound, rows, meanPower, pairs, perspective, abs_of_nonneg x₀,
      abs_of_nonneg y₀, abs_of_nonneg m₀, abs_of_nonneg n01, abs_of_nonneg n02,
      abs_of_nonneg n12, abs_one] using hNear

private theorem perspective_scale_value (p m f s : ℝ) :
    perspective p m (s*f)=|s|^p*perspective p m f := by
  unfold perspective
  rw [show (s*f)/m=s*(f/m) by ring,abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  ring

private theorem scale_relative {p reserve a b d x y z s : ℝ}
    (h : RelativeBound p reserve a b d x y z) : RelativeBound p reserve a b d (s*x) (s*y) (s*z) := by
  have A : rows p a b d (s*x) (s*y) (s*z)=|s|^p*rows p a b d x y z := by
    unfold rows
    simp only [abs_mul, Real.mul_rpow (abs_nonneg s) (abs_nonneg _)]
    ring
  have B : meanPower p a b d (s*x) (s*y) (s*z)=|s|^p*meanPower p a b d x y z := by
    unfold meanPower
    rw [show a*(s*x)+b*(s*y)+d*(s*z)=s*(a*x+b*y+d*z) by ring,
      abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have C : pairs p a b d (s*x) (s*y) (s*z)=|s|^p*pairs p a b d x y z := by
    unfold pairs
    rw [show a*(s*x)+b*(s*y)=s*(a*x+b*y) by ring,
      show a*(s*x)+d*(s*z)=s*(a*x+d*z) by ring,
      show b*(s*y)+d*(s*z)=s*(b*y+d*z) by ring]
    simp only [perspective_scale_value]
    ring
  unfold RelativeBound at h ⊢
  rw [A,B,C]
  have positive := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg s) p)
  nlinarith only [positive]

private theorem at_max_last {p η reserve a b d x y z : ℝ}
    (hp : 2≤p) (hη : 0<η) (hη₁ : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1)
    (hx : |x|≤ |z|) (hy : |y|≤ |z|)
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : FarAt p η reserve) :
    RelativeBound p reserve a b d x y z := by
  by_cases hz : z=0
  · rw [hz,abs_zero] at hx hy
    have xz := abs_eq_zero.mp (hx.antisymm (abs_nonneg _))
    have yz := abs_eq_zero.mp (hy.antisymm (abs_nonneg _))
    subst x; subst y; subst z
    have hp₀ : p≠0 := by linarith only [hp]
    simp [RelativeBound,rows,meanPower,pairs,perspective,Real.zero_rpow hp₀]
  have nX : (x/z)∈Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hz)).2 hx
  have nY : (y/z)∈Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hz)).2 hy
  have bound : RelativeBound p reserve a b d (x/z) (y/z) 1 := by
    rcases le_total (x/z) (y/z) with le | le
    · exact normalized_ordered hp hη hη₁ ha hb hd mass nX.1 le nY.2 hReserve covered
    · exact swap_first.mp (normalized_ordered hp hη hη₁ hb ha hd (by linarith only [mass])
        nY.1 le nX.2 hReserve covered)
  have h := scale_relative (s:=z) bound
  simpa only [mul_one,show z*(x/z)=x by field_simp [hz],show z*(y/z)=y by field_simp [hz] ] using h

theorem relative_gap_all_rays_at {p η reserve a b d x y z : ℝ}
    (hp : 2≤p) (hη : 0<η) (hη₁ : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1)
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : FarAt p η reserve) :
    meanPower p a b d x y z≤rows p a b d x y z ∧ RelativeBound p reserve a b d x y z := by
  have ap := hη.trans_le ha
  have bp := hη.trans_le hb
  have dp := hη.trans_le hd
  constructor
  · let m : Fin 3→ℝ := ![a,b,d]
    let f : Fin 3→ℝ := ![a*x,b*y,d*z]
    have hm (i : Fin 3) : 0<m i := by fin_cases i; exacts [ap,bp,dp]
    have ht : (1:ℝ)=∑ i, (fun _ : Fin 3 ↦ (1:ℝ)) i*m i := by
      simpa [Fin.sum_univ_three,m] using mass.symm
    have h := perspective_jensen (l:=fun _ : Fin 3 ↦ (1:ℝ)) (m:=m) (f:=f)
      (by linarith only [hp] : 1≤p) (fun _ ↦ zero_le_one) hm zero_lt_one ht
    simpa [Fin.sum_univ_three,perspective,m,f,rows,meanPower,ap.ne',bp.ne',dp.ne',mul_div_cancel_left₀] using h
  rcases le_total |x| |z| with hx | hx
  · rcases le_total |y| |z| with hy | hy
    · exact at_max_last hp hη hη₁ ha hb hd mass hx hy hReserve covered
    · exact swap_last.mp (at_max_last hp hη hη₁ ha hd hb (by linarith only [mass])
        (hx.trans hy) hy hReserve covered)
  · rcases le_total |y| |x| with hy | hy
    · have h := at_max_last (x:=y) (y:=z) (z:=x) hp hη hη₁ hb hd ha
        (by linarith only [mass]) hy hx hReserve covered
      exact swap_first.mp (swap_last.mp h)
    · exact swap_last.mp (at_max_last hp hη hη₁ ha hd hb (by linarith only [mass]) hy
        (hx.trans hy) hReserve covered)

theorem relative_gap_all_rays {p η reserve a b d x y z : ℝ}
    (hp : p∈Icc (27/10:ℝ) (11/4)) (hη : 0<η) (hη₁ : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1)
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : CoveredBox η reserve ![0,0,-1,0] ![1,1,1/2,1]) :
    meanPower p a b d x y z≤rows p a b d x y z ∧ RelativeBound p reserve a b d x y z :=
  relative_gap_all_rays_at (by linarith only [hp.1]) hη hη₁ ha hb hd mass hReserve (covered p hp)


theorem reserve_le_near_equal {p η reserve : ℝ} (hp : p≤3) (hη : 0<η) (hη₁ : η<1)
    (h : reserve≤(η/(1-η))/2) : reserve≤η/(1-η)*(1/2:ℝ)^(p-2) := by
  have hPower : (1/2:ℝ)≤(1/2:ℝ)^(p-2) :=
    Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by linarith only [hp])
  have hScale := mul_le_mul_of_nonneg_left hPower (div_nonneg hη.le (sub_pos.mpr hη₁).le)
  nlinarith only [h,hScale]

private theorem perspective_value (p m f : ℝ) (hm : 0<m) :
    perspective p m f=m^(1-p)*|f|^p := by
  unfold perspective
  rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le,Real.rpow_sub hm,Real.rpow_one]
  ring

private theorem perspective_mass_scale (p m f u : ℝ) (hu : 0<u) (hm : 0<m) :
    perspective p (u*m) (u*f)=u*perspective p m f := by
  unfold perspective
  rw [show (u*f)/(u*m)=f/m by field_simp [hu.ne',hm.ne'] ]
  ring

theorem relative_gap_raw_at {p η reserve w₁ w₂ w₃ f₀ f₁ f₂ f₃ : ℝ}
    (hp : 2≤p) (hη : 0<η) (hη₁ : η<1/3)
    (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃) (hSum : f₀+f₁+f₂+f₃=0)
    (ha₁ : η≤w₁/(w₁+w₂+w₃)) (ha₂ : η≤w₂/(w₁+w₂+w₃)) (ha₃ : η≤w₃/(w₁+w₂+w₃))
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : FarAt p η reserve) :
    let U := w₁+w₂+w₃
    let A := w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p
    let B := U^(1-p)*|f₀|^p
    B≤A ∧
      (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p≤
        (1-reserve)*A+(1+reserve)*B := by
  intro U A B
  let a := w₁/U
  let b := w₂/U
  let d := w₃/U
  let x := f₁/w₁
  let y := f₂/w₂
  let z := f₃/w₃
  have hU : 0<U := by dsimp only [U]; positivity
  have hMass : a+b+d=1 := by
    dsimp only [a,b,d]
    rw [← add_div,← add_div,show w₁+w₂+w₃=U from rfl,div_self hU.ne']
  obtain ⟨hJ,hP⟩ := relative_gap_all_rays_at
    (a:=a) (b:=b) (d:=d) (x:=x) (y:=y) (z:=z) hp hη hη₁ ha₁ ha₂ ha₃ hMass hReserve covered
  have wa : U*a=w₁ := by dsimp only [a]; field_simp [hU.ne']
  have wb : U*b=w₂ := by dsimp only [b]; field_simp [hU.ne']
  have wd : U*d=w₃ := by dsimp only [d]; field_simp [hU.ne']
  have fx : U*(a*x)=f₁ := by rw [← mul_assoc,wa]; dsimp only [x]; field_simp [hw₁.ne']
  have fy : U*(b*y)=f₂ := by rw [← mul_assoc,wb]; dsimp only [y]; field_simp [hw₂.ne']
  have fz : U*(d*z)=f₃ := by rw [← mul_assoc,wd]; dsimp only [z]; field_simp [hw₃.ne']
  have rowEq : U*rows p a b d x y z=A := by
    have s₁ : U*(a*|x|^p)=w₁^(1-p)*|f₁|^p := by
      rw [← mul_assoc,wa]; exact perspective_value p w₁ f₁ hw₁
    have s₂ : U*(b*|y|^p)=w₂^(1-p)*|f₂|^p := by
      rw [← mul_assoc,wb]; exact perspective_value p w₂ f₂ hw₂
    have s₃ : U*(d*|z|^p)=w₃^(1-p)*|f₃|^p := by
      rw [← mul_assoc,wd]; exact perspective_value p w₃ f₃ hw₃
    unfold rows
    rw [mul_add,mul_add,s₁,s₂,s₃]
  have meanEq : U*meanPower p a b d x y z=B := by
    have equal : U*(a*x+b*y+d*z)=-f₀ := by rw [mul_add,mul_add,fx,fy,fz]; linarith only [hSum]
    have eq : a*x+b*y+d*z=(-f₀)/U := (eq_div_iff hU.ne').2 (by nlinarith only [equal])
    unfold meanPower
    rw [eq,abs_div,abs_neg,← abs_div]
    exact perspective_value p U f₀ hU
  have pairEq : U*pairs p a b d x y z=
      (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p := by
    have ab : 0<a+b := add_pos (hη.trans_le ha₁) (hη.trans_le ha₂)
    have ad : 0<a+d := add_pos (hη.trans_le ha₁) (hη.trans_le ha₃)
    have bd : 0<b+d := add_pos (hη.trans_le ha₂) (hη.trans_le ha₃)
    unfold pairs
    rw [mul_add,mul_add,← perspective_mass_scale _ _ _ _ hU ab,← perspective_mass_scale _ _ _ _ hU ad,
      ← perspective_mass_scale _ _ _ _ hU bd]
    simp only [mul_add,wa,wb,wd,fx,fy,fz]
    rw [perspective_value p (w₁+w₂) (f₁+f₂) (add_pos hw₁ hw₂),
      perspective_value p (w₁+w₃) (f₁+f₃) (add_pos hw₁ hw₃),
      perspective_value p (w₂+w₃) (f₂+f₃) (add_pos hw₂ hw₃),
      show f₁+f₂=-(f₀+f₃) by linarith only [hSum],
      show f₁+f₃=-(f₀+f₂) by linarith only [hSum],
      show f₂+f₃=-(f₀+f₁) by linarith only [hSum] ]
    simp only [abs_neg]
    ring
  have jensen := mul_le_mul_of_nonneg_left hJ hU.le
  rw [meanEq,rowEq] at jensen
  refine ⟨jensen,?_⟩
  unfold RelativeBound at hP
  have shift := mul_le_mul_of_nonneg_left hP hU.le
  rw [pairEq,mul_add,show U*((1-reserve)*rows p a b d x y z)=(1-reserve)*(U*rows p a b d x y z) by ring,
    show U*((1+reserve)*meanPower p a b d x y z)=(1+reserve)*(U*meanPower p a b d x y z) by ring,
    rowEq,meanEq] at shift
  exact shift

theorem relative_gap_raw {p η reserve w₁ w₂ w₃ f₀ f₁ f₂ f₃ : ℝ}
    (hp : p∈Icc (27/10:ℝ) (11/4)) (hη : 0<η) (hη₁ : η<1/3)
    (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃) (hSum : f₀+f₁+f₂+f₃=0)
    (ha₁ : η≤w₁/(w₁+w₂+w₃)) (ha₂ : η≤w₂/(w₁+w₂+w₃)) (ha₃ : η≤w₃/(w₁+w₂+w₃))
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : CoveredBox η reserve ![0,0,-1,0] ![1,1,1/2,1]) :
    let U := w₁+w₂+w₃
    let A := w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p
    let B := U^(1-p)*|f₀|^p
    B≤A ∧
      (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p≤
        (1-reserve)*A+(1+reserve)*B :=
  relative_gap_raw_at (by linarith only [hp.1]) hη hη₁ hw₁ hw₂ hw₃ hSum ha₁ ha₂ ha₃ hReserve (covered p hp)


end HlawkaDualHalfAllRays
end

section
open HlawkaDualHalfFar HlawkaDualHalfAllRays
open scoped BigOperators

namespace HlawkaDualHalfWeightBoundary

private theorem perspective_mix {p l r m n f g : ℝ} (hp : 1≤p) (hl : 0≤l) (hr : 0≤r)
    (hSum : l+r=1) (hm : 0<m) (hn : 0<n) :
    perspective p (l*m+r*n) (l*f+r*g)≤l*perspective p m f+r*perspective p n g := by
  have hM : 0<l*m+r*n := by
    rcases hl.eq_or_lt with h|h
    · have hR : r=1 := by linarith only [h,hSum]
      simpa [← h,hR] using hn
    · exact add_pos_of_pos_of_nonneg (mul_pos h hm) (mul_nonneg hr hn.le)
  have weights (i : Fin 2) : 0≤(![l,r] : Fin 2 → ℝ) i := by
    fin_cases i <;> assumption
  have masses (i : Fin 2) : 0<(![m,n] : Fin 2 → ℝ) i := by
    fin_cases i <;> assumption
  have bound := perspective_jensen (l := ![l,r]) (m := ![m,n]) (f := ![f,g])
    hp weights masses hM (by simp [Fin.sum_univ_two])
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using bound

private theorem pair_mix {p l r a b a' b' x y : ℝ} (hp : 1≤p) (hl : 0≤l) (hr : 0≤r)
    (hSum : l+r=1) (hA : 0<a+b) (hB : 0<a'+b') :
    perspective p ((l*a+r*a')+(l*b+r*b')) ((l*a+r*a')*x+(l*b+r*b')*y)≤
      l*perspective p (a+b) (a*x+b*y)+r*perspective p (a'+b') (a'*x+b'*y) := by
  rw [show (l*a+r*a')+(l*b+r*b')=l*(a+b)+r*(a'+b') by ring,
      show (l*a+r*a')*x+(l*b+r*b')*y=l*(a*x+b*y)+r*(a'*x+b'*y) by ring]
  exact perspective_mix hp hl hr hSum hA hB

private theorem relative_mix {p c l r a b d a' b' d' x y z : ℝ}
    (hp : 1≤p) (hl : 0≤l) (hr : 0≤r) (hSum : l+r=1)
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (ha' : 0<a') (hb' : 0<b') (hd' : 0<d')
    (mean : a*x+b*y+d*z=a'*x+b'*y+d'*z)
    (left : RelativeBound p c a b d x y z) (right : RelativeBound p c a' b' d' x y z) :
    RelativeBound p c (l*a+r*a') (l*b+r*b') (l*d+r*d') x y z := by
  have ab := pair_mix (x := x) (y := y) hp hl hr hSum (add_pos ha hb) (add_pos ha' hb')
  have ad := pair_mix (x := x) (y := z) hp hl hr hSum (add_pos ha hd) (add_pos ha' hd')
  have bd := pair_mix (x := y) (y := z) hp hl hr hSum (add_pos hb hd) (add_pos hb' hd')
  have common : meanPower p a' b' d' x y z=meanPower p a b d x y z := by
    unfold meanPower
    rw [← mean]
  have mixed : meanPower p (l*a+r*a') (l*b+r*b') (l*d+r*d') x y z=meanPower p a b d x y z := by
    unfold meanPower
    congr 2
    calc
      _ = l*(a*x+b*y+d*z)+r*(a'*x+b'*y+d'*z) := by ring
      _ = _ := by rw [← mean,← add_mul,hSum,one_mul]
  unfold RelativeBound at left right ⊢
  calc
    _ ≤ l*pairs p a b d x y z+r*pairs p a' b' d' x y z := by
      unfold pairs
      linarith only [ab,ad,bd]
    _ ≤ l*((1-c)*rows p a b d x y z+(1+c)*meanPower p a b d x y z)+
        r*((1-c)*rows p a' b' d' x y z+(1+c)*meanPower p a' b' d' x y z) :=
      add_le_add (mul_le_mul_of_nonneg_left left hl) (mul_le_mul_of_nonneg_left right hr)
    _ = _ := by
      rw [common,mixed]
      unfold rows
      linear_combination ((1+c)*meanPower p a b d x y z)*hSum

private theorem weight_endpoint {A B r s : ℝ} (hA : 0<A) (hB : 0<B) (hr : 0≤r) (hs : 0≤s)
    (hBoth : 0<r+s) : ∃ u : ℝ, 0<u ∧ u*r≤A ∧ u*s≤B ∧ (u*r=A ∨ u*s=B) := by
  rcases le_total (r*B) (s*A) with h|h
  · have hsp : 0<s := by
      by_contra! hzero
      have hz := hs.antisymm hzero
      have hR : 0<r := by linarith only [hBoth,hz]
      rw [← hz,zero_mul] at h
      exact (not_le_of_gt (mul_pos hR hB)) h
    have clamp : (B/s)*s=B := by field_simp
    have bound : (B/s)*r≤A := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hsp).2 (by nlinarith only [h])
    exact ⟨B/s,div_pos hB hsp,bound,clamp.le,Or.inr clamp⟩
  · have hrp : 0<r := by
      by_contra! hzero
      have hz := hr.antisymm hzero
      have hS : 0<s := by linarith only [hBoth,hz]
      rw [← hz,zero_mul] at h
      exact (not_le_of_gt (mul_pos hS hA)) h
    have clamp : (A/r)*r=A := by field_simp
    have bound : (A/r)*s≤B := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hrp).2 (by nlinarith only [h])
    exact ⟨A/r,div_pos hA hrp,clamp.le,bound,Or.inl clamp⟩

theorem relative_of_weight_boundary {p η c x y z : ℝ} (hp : 1≤p) (hη : 0<η)
    (hxy : x≤y) (hyz : y≤z) (hxz : x<z)
    (boundary : ∀ a b d : ℝ, η≤a → η≤b → η≤d → a+b+d=1 →
      (a=η ∨ b=η ∨ d=η) → RelativeBound p c a b d x y z)
    {a b d : ℝ} (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1) :
    RelativeBound p c a b d x y z := by
  by_cases edge : a=η ∨ b=η ∨ d=η
  · exact boundary a b d ha hb hd mass edge
  have ha' : 0<a-η := sub_pos.mpr (lt_of_le_of_ne ha (fun h ↦ edge (Or.inl h.symm)))
  have hb' : 0<b-η := sub_pos.mpr (lt_of_le_of_ne hb (fun h ↦ edge (Or.inr (Or.inl h.symm))))
  have hd' : 0<d-η := sub_pos.mpr (lt_of_le_of_ne hd (fun h ↦ edge (Or.inr (Or.inr h.symm))))
  let r := z-y
  let s := y-x
  have hr : 0≤r := sub_nonneg.mpr hyz
  have hs : 0≤s := sub_nonneg.mpr hxy
  have ht : 0<r+s := by dsimp [r,s]; linarith only [hxz]
  let L := (b-η)/(r+s)
  have hL : 0<L := div_pos hb' ht
  have clamp : b-L*(r+s)=η := by dsimp [L]; field_simp [ht.ne'] <;> ring
  obtain ⟨U,hU,boundA,boundD,edgeR⟩ := weight_endpoint ha' hd' hr hs ht
  have mL : a+L*r+(b-L*(r+s))+(d+L*s)=1 := by linarith only [mass]
  have mR : a-U*r+(b+U*(r+s))+(d-U*s)=1 := by linarith only [mass]
  have aL : η≤a+L*r := ha.trans (le_add_of_nonneg_right (mul_nonneg hL.le hr))
  have dL : η≤d+L*s := hd.trans (le_add_of_nonneg_right (mul_nonneg hL.le hs))
  have aR : η≤a-U*r := by linarith only [boundA]
  have bR : η≤b+U*(r+s) := hb.trans (le_add_of_nonneg_right (mul_nonneg hU.le ht.le))
  have dR : η≤d-U*s := by linarith only [boundD]
  have rEdge : a-U*r=η ∨ b+U*(r+s)=η ∨ d-U*s=η := by
    rcases edgeR with h|h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (Or.inr (by linarith only [h]))
  have left := boundary _ _ _ aL clamp.ge dL mL (Or.inr (Or.inl clamp))
  have right := boundary _ _ _ aR bR dR mR rEdge
  let l := U/(L+U)
  let u := L/(L+U)
  have total : 0<L+U := add_pos hL hU
  have hAvg : l+u=1 := by dsimp [l,u]; field_simp [total.ne'] <;> ring
  have drift : (a+L*r)*x+(b-L*(r+s))*y+(d+L*s)*z=
      (a-U*r)*x+(b+U*(r+s))*y+(d-U*s)*z := by dsimp [r,s]; ring
  have combined := relative_mix hp (div_nonneg hU.le total.le) (div_nonneg hL.le total.le) hAvg
    (hη.trans_le aL) (hη.trans_le clamp.ge) (hη.trans_le dL)
    (hη.trans_le aR) (hη.trans_le bR) (hη.trans_le dR) drift left right
  have restored (m v : ℝ) : l*(m+L*v)+u*(m-U*v)=m := by
    dsimp [l,u]
    field_simp [total.ne']
    <;> ring
  rw [restored a r,restored d s] at combined
  have second : l*(b-L*(r+s))+u*(b+U*(r+s))=b := by
    dsimp [l,u]
    field_simp [total.ne']
    <;> ring
  rwa [second] at combined


end HlawkaDualHalfWeightBoundary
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
open Set HlawkaDualHalfFar HlawkaDualHalfAllRays HlawkaDualHalfWeightBoundary HlawkaDualHalfClosedTree
open scoped BigOperators

namespace HlawkaDualHalfWeightFaces

private theorem chart_floor {η : ℝ} (hη : η≤1/3) {u : Fin 4 → ℝ}
    (h0 : u 0∈Icc 0 1) (h1 : u 1∈Icc 0 1) (i : Fin 3) : η≤lightMass η u i := by
  have h : 0≤1-3*η := by linarith only [hη]
  fin_cases i
  · exact le_add_of_nonneg_right (mul_nonneg h h0.1)
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg h (sub_nonneg.mpr h0.2)) h1.1)
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg h (sub_nonneg.mpr h0.2)) (sub_nonneg.mpr h1.2))

private theorem chart_relation {p η c : ℝ} {u : Fin 4 → ℝ} (hw : ∀ i,0<lightMass η u i) :
    0≤cubeGap p η c u ↔ RelativeBound p c (lightMass η u 0) (lightMass η u 1) (lightMass η u 2)
      (ray u 0) (ray u 1) (ray u 2) := by
  have row (i : Fin 3) : perspective p (lightMass η u i) (lightMass η u i*ray u i)=lightMass η u i*|ray u i|^p := by
    unfold perspective
    rw [show lightMass η u i * ray u i / lightMass η u i = ray u i by field_simp [(hw i).ne']]
  have avg (z : ℝ) : perspective p 1 z=|z|^p := by simp [perspective]
  have terms : cubeGap p η c u=
      (1-c)*rows p (lightMass η u 0) (lightMass η u 1) (lightMass η u 2) (ray u 0) (ray u 1) (ray u 2)+
      (1+c)*meanPower p (lightMass η u 0) (lightMass η u 1) (lightMass η u 2) (ray u 0) (ray u 1) (ray u 2)-
      pairs p (lightMass η u 0) (lightMass η u 1) (lightMass η u 2) (ray u 0) (ray u 1) (ray u 2) := by
    unfold cubeGap cubePositiveMass cubePositiveValue cubePairMass cubePairValue
    simp [Fin.sum_univ_three,Fin.sum_univ_four,relativeCoeff,positiveProfile,pairedProfile,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,row,avg,rows,meanPower,pairs,lightValue]
    <;> ring
  rw [terms]
  exact sub_nonneg

def FaceAt (p η c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ u : Fin 4 → ℝ, (∀ i, u i∈Icc (lo i) (hi i)) → 0≤cubeGap p η c u

theorem covered_faces_at {p η c : ℝ} (hp : 1≤p) (hη : 0<η) (hη₁ : η<1/3)
    (first : FaceAt p η c ![0,0,-1,0] ![0,1,1/2,1])
    (second : FaceAt p η c ![0,0,-1,0] ![1,0,1/2,1])
    (third : FaceAt p η c ![0,1,-1,0] ![1,1,1/2,1]) :
    FaceAt p η c ![0,0,-1,0] ![1,1,1/2,1] := by
  intro u hu
  have u0 : u 0∈Icc (0:ℝ) 1 := hu 0
  have u1 : u 1∈Icc (0:ℝ) 1 := hu 1
  have u2 : u 2∈Icc (-1:ℝ) (1/2) := hu 2
  have u3 : u 3∈Icc (0:ℝ) 1 := hu 3
  let x := ray u 0
  let y := ray u 1
  let z := ray u 2
  have hxy : x≤y := by
    change u 2≤u 2+(1-u 2)*u 3
    exact le_add_of_nonneg_right (mul_nonneg (by linarith only [u2.2]) u3.1)
  have hyz : y≤z := by
    change u 2+(1-u 2)*u 3≤1
    have h := mul_nonneg (show 0≤1-u 2 by linarith only [u2.2]) (sub_nonneg.mpr u3.2)
    nlinarith only [h]
  have hxz : x<z := by change u 2<1; linarith only [u2.2]
  have masses (i : Fin 3) := chart_floor hη₁.le u0 u1 i
  apply (chart_relation (fun i ↦ hη.trans_le (masses i))).mpr
  refine relative_of_weight_boundary hp hη hxy hyz hxz ?_
    (masses 0) (masses 1) (masses 2) (by simpa only [Fin.sum_univ_three] using lightMass_total η u)
  intro a b d ha hb hd hMass boundary
  have base : 0<1-3*η := by linarith only [hη₁]
  let r := (a-η)/(1-3*η)
  let s := (b-η)/(1-3*η)
  have runit : r∈Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha) base.le,(div_le_one base).2 (by linarith only [hMass,hb,hd])⟩
  have sunit : s∈Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hb) base.le,(div_le_one base).2 (by linarith only [hMass,ha,hd])⟩
  have rLift : (1-3*η)*r=a-η := by dsimp [r]; field_simp [base.ne']
  have sLift : (1-3*η)*s=b-η := by dsimp [s]; field_simp [base.ne']
  have chart {lo hi : Fin 4 → ℝ} (gate : FaceAt p η c lo hi) (R S : ℝ)
      (hR : R∈Icc (lo 0) (hi 0)) (hS : S∈Icc (lo 1) (hi 1))
      (hX : u 2∈Icc (lo 2) (hi 2)) (hT : u 3∈Icc (lo 3) (hi 3))
      (RN : R∈Icc 0 1) (SN : S∈Icc 0 1) :
      RelativeBound p c (lightMass η ![R,S,u 2,u 3] 0) (lightMass η ![R,S,u 2,u 3] 1)
        (lightMass η ![R,S,u 2,u 3] 2) x y z := by
    let v : Fin 4 → ℝ := ![R,S,u 2,u 3]
    have hv (i : Fin 4) : v i∈Icc (lo i) (hi i) := by
      fin_cases i
      exacts [hR,hS,hX,hT]
    have hm (i : Fin 3) : 0<lightMass η v i := hη.trans_le (chart_floor hη₁.le RN SN i)
    exact (chart_relation hm).mp (gate v hv)
  rcases boundary with same|same|same
  · have order := chart first 0 s (by norm_num [Set.mem_Icc]) sunit u2 u3 (by norm_num [Set.mem_Icc]) sunit
    change RelativeBound p c (η+(1-3*η)*0) (η+(1-3*η)*(1-0)*s) (η+(1-3*η)*(1-0)*(1-s)) x y z at order
    have e0 : η+(1-3*η)*0=a := by linarith only [same]
    have e1 : η+(1-3*η)*(1-0)*s=b := by nlinarith only [sLift]
    have e2 : η+(1-3*η)*(1-0)*(1-s)=d := by nlinarith only [sLift,same,hMass]
    rwa [e0,e1,e2] at order
  · have order := chart second r 0 runit (by norm_num [Set.mem_Icc]) u2 u3 runit (by norm_num [Set.mem_Icc])
    change RelativeBound p c (η+(1-3*η)*r) (η+(1-3*η)*(1-r)*0) (η+(1-3*η)*(1-r)*(1-0)) x y z at order
    have e0 : η+(1-3*η)*r=a := by linarith only [rLift]
    have e1 : η+(1-3*η)*(1-r)*0=b := by linarith only [same]
    have e2 : η+(1-3*η)*(1-r)*(1-0)=d := by nlinarith only [rLift,same,hMass]
    rwa [e0,e1,e2] at order
  · have order := chart third r 1 runit (by norm_num [Set.mem_Icc]) u2 u3 runit (by norm_num [Set.mem_Icc])
    change RelativeBound p c (η+(1-3*η)*r) (η+(1-3*η)*(1-r)*1) (η+(1-3*η)*(1-r)*(1-1)) x y z at order
    have e0 : η+(1-3*η)*r=a := by linarith only [rLift]
    have e1 : η+(1-3*η)*(1-r)*1=b := by nlinarith only [rLift,same,hMass]
    have e2 : η+(1-3*η)*(1-r)*(1-1)=d := by simp [same]
    rwa [e0,e1,e2] at order

theorem coveredBox_of_weight_faces {η c : ℝ} (hη : 0<η) (hη₁ : η<1/3)
    (first : CoveredBox η c ![0,0,-1,0] ![0,1,1/2,1])
    (second : CoveredBox η c ![0,0,-1,0] ![1,0,1/2,1])
    (third : CoveredBox η c ![0,1,-1,0] ![1,1,1/2,1]) :
    CoveredBox η c ![0,0,-1,0] ![1,1,1/2,1] := by
  intro p hp
  exact covered_faces_at (by linarith only [hp.1]) hη hη₁ (first p hp) (second p hp) (third p hp)

theorem coveredRange_of_weight_faces {p₀ p₁ η c : ℝ} (lower : 1≤p₀) (hη : 0<η) (hη₁ : η<1/3)
    (first : CoveredRange p₀ p₁ η c ![0,0,-1,0] ![0,1,1/2,1])
    (second : CoveredRange p₀ p₁ η c ![0,0,-1,0] ![1,0,1/2,1])
    (third : CoveredRange p₀ p₁ η c ![0,1,-1,0] ![1,1,1/2,1]) :
    CoveredRange p₀ p₁ η c ![0,0,-1,0] ![1,1,1/2,1] := by
  intro p hp
  exact covered_faces_at (lower.trans hp.1) hη hη₁ (first p hp) (second p hp) (third p hp)



end HlawkaDualHalfWeightFaces
end

section
open Set HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfClosedTree

namespace HlawkaDualHalfRangeTree

structure Exponents where
  lowerNum : ℕ
  lowerDen : ℕ
  upperNum : ℕ
  upperDen : ℕ

def Exponents.lower (t : Exponents) : ℚ := (t.lowerNum:ℚ)/t.lowerDen
def Exponents.upper (t : Exponents) : ℚ := (t.upperNum:ℚ)/t.upperDen
def Exponents.error (t : Exponents) : ℚ := (t.upper-t.lower)^2/50

structure Exponents.Valid (t : Exponents) : Prop where
  lowerDen_pos : 0<t.lowerDen
  upperDen_pos : 0<t.upperDen
  lower_ge_one : t.lowerDen≤t.lowerNum
  upper_ge_one : t.upperDen≤t.upperNum
  start : (27/10:ℚ)≤t.lower
  order : t.lower<t.upper

theorem covered_range_split {p₀ p₁ e c midpoint : ℚ} {lo hi : Fin 4 → ℚ} (axis : Fin 4)
    (hL : CoveredRange (p₀:ℝ) (p₁:ℝ) (e:ℝ) (c:ℝ) (realVector lo) (realVector (Function.update hi axis midpoint)))
    (hU : CoveredRange (p₀:ℝ) (p₁:ℝ) (e:ℝ) (c:ℝ) (realVector (Function.update lo axis midpoint)) (realVector hi)) :
    CoveredRange (p₀:ℝ) (p₁:ℝ) (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  rw [realVector_update] at hL hU
  intro p hp u hu
  rcases le_total (u axis) (midpoint:ℝ) with lower|upper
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

def check (t : Exponents) (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Bool
  | .cell lower upper => decide (RationalCube e lo hi) &&
    decide (lower.valid t.lowerNum t.lowerDen e c t.error lo hi) &&
    decide (upper.valid t.upperNum t.upperDen e c t.error lo hi)
  | .split axis midpoint lower upper =>
    check t e c lo (Function.update hi axis midpoint) lower && check t e c (Function.update lo axis midpoint) hi upper

theorem sound_checked {t : Exponents} {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (ht : t.Valid) (hc : (c:ℝ) ∈ Icc 0 1) (h : check t e c lo hi tree=true) :
    CoveredRange (t.lower:ℝ) (t.upper:ℝ) (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] at h
    obtain ⟨normal,checkLow,checkHigh⟩ := h
    have low := EndpointData.sound ht.lowerDen_pos ht.lower_ge_one checkLow
    have high := EndpointData.sound ht.upperDen_pos ht.upper_ge_one checkHigh
    have hp : (27/10:ℝ)≤(t.lower:ℝ) := by
      have bound := (Rat.cast_le.mpr ht.start : (((27/10:ℚ):ℝ))≤(t.lower:ℝ))
      simpa only [show (((27/10:ℚ):ℝ))=(27/10:ℝ) by norm_num] using bound
    have range : (t.lower:ℝ)<(t.upper:ℝ) := by exact_mod_cast ht.order
    have error : (t.error:ℝ)=((t.upper:ℝ)-(t.lower:ℝ))^2/50 := by simp [Exponents.error]
    have p₀ : ((t.lowerNum:ℝ)/t.lowerDen)=(t.lower:ℝ) := by simp [Exponents.lower]
    have p₁ : ((t.upperNum:ℝ)/t.upperDen)=(t.upper:ℝ) := by simp [Exponents.upper]
    rw [error,p₀] at low
    rw [error,p₁] at high
    exact covered_closed_range hp range hc (normalized_of_rational normal) low high
  | split axis midpoint lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := Bool.and_eq_true_iff.mp h
    exact covered_range_split axis (ihL hL) (ihU hU)



end HlawkaDualHalfRangeTree
end

open HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfClosedTree HlawkaDualHalfRangeTree HlawkaDualHalfWeightFaces
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checked_HlawkaHalfEta19FacesFirstPart000 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]) (realVector (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ))) := by
  have hLQ : (![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector (![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : ((Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) : Fin 4 → ℚ) = (![0,1,1/2,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector ((Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) : Fin 4 → ℚ) = (![0,1,1/2,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_000.1

private theorem checked_HlawkaHalfEta19FacesSecondPart001 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ))) (realVector (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ))) := by
  have hLQ : ((Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) : Fin 4 → ℚ) = (![0,0,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector ((Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) : Fin 4 → ℚ) = (![0,0,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : ((Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1/2,0,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector ((Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1/2,0,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_000.2

private theorem checked_HlawkaHalfEta19FacesThirdPart000 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)]) (realVector (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 3 (1/2 : ℚ))) := by
  have hLQ : (![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,1,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector (![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,1,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : ((Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 3 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1,1,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector ((Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 3 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1,1,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_001.1

private theorem checked_HlawkaHalfEta19FacesThirdPart002 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ))) (realVector (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ))) := by
  have hLQ : ((Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) : Fin 4 → ℚ) = (![0,1,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector ((Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) : Fin 4 → ℚ) = (![0,1,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : ((Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) : Fin 4 → ℚ) = (![1,1,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector ((Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) : Fin 4 → ℚ) = (![1,1,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_001.2

private theorem checked_HlawkaHalfEta19FacesFirstPart001 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ))) (realVector ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]) := by
  have hLQ : ((Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) : Fin 4 → ℚ) = (![0,0,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector ((Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) : Fin 4 → ℚ) = (![0,0,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : (![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![0,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector (![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![0,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_002.1

private theorem checked_HlawkaHalfEta19FacesThirdPart003 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ))) (realVector (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ))) := by
  have hLQ : ((Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) : Fin 4 → ℚ) = (![0,1,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector ((Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) : Fin 4 → ℚ) = (![0,1,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : ((Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1/2,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector ((Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1/2,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_002.2

private theorem checked_HlawkaHalfEta19FacesSecondPart000 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]) (realVector (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ))) := by
  have hLQ : (![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector (![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : ((Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) : Fin 4 → ℚ) = (![1,0,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector ((Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) : Fin 4 → ℚ) = (![1,0,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_003.1

private theorem checked_HlawkaHalfEta19FacesThirdPart004 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) 0 (1/2 : ℚ))) (realVector ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]) := by
  have hLQ : ((Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) 0 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1/2,1,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector ((Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) 0 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1/2,1,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : (![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![1,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector (![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![1,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_003.2

private theorem checked_HlawkaHalfEta19FacesThirdPart001 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ))) (realVector (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ))) := by
  have hLQ : ((Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) : Fin 4 → ℚ) = (![0,1,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector ((Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) : Fin 4 → ℚ) = (![0,1,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : ((Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) : Fin 4 → ℚ) = (![1,1,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector ((Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) : Fin 4 → ℚ) = (![1,1,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_004.1

private theorem checked_HlawkaHalfEta30HigherFacesFirstPart000 : CoveredRange ((11/4 : ℚ) : ℝ) ((16/5 : ℚ) : ℝ) ((3/10 : ℚ) : ℝ) ((27/200 : ℚ) : ℝ) (realVector ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]) (realVector ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]) := by
  have hLQ : (![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector (![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : (![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![0,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector (![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![0,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((3/10:ℚ):ℝ))=(3/10:ℝ) := by norm_num
  have hc : (((27/200:ℚ):ℝ))=(27/200:ℝ) := by norm_num
  have hpL : (((11/4:ℚ):ℝ))=(11/4:ℝ) := by norm_num
  have hpU : (((16/5:ℚ):ℝ))=(16/5:ℝ) := by norm_num
  simpa only [CoveredRange,hpL,hpU,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_004.2

private theorem checked_HlawkaHalfEta19FacesSecondPart002 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ))) (realVector (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ))) := by
  have hLQ : ((Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1/2,0,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector ((Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) : Fin 4 → ℚ) = (![1/2,0,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : ((Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) : Fin 4 → ℚ) = (![1,0,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector ((Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) : Fin 4 → ℚ) = (![1,0,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_005.1

private theorem checked_HlawkaHalfEta30HigherFacesSecondPart000 : CoveredRange ((11/4 : ℚ) : ℝ) ((16/5 : ℚ) : ℝ) ((3/10 : ℚ) : ℝ) ((27/200 : ℚ) : ℝ) (realVector ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]) (realVector ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)]) := by
  have hLQ : (![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector (![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : (![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![1,0,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector (![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![1,0,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((3/10:ℚ):ℝ))=(3/10:ℝ) := by norm_num
  have hc : (((27/200:ℚ):ℝ))=(27/200:ℝ) := by norm_num
  have hpL : (((11/4:ℚ):ℝ))=(11/4:ℝ) := by norm_num
  have hpU : (((16/5:ℚ):ℝ))=(16/5:ℝ) := by norm_num
  simpa only [CoveredRange,hpL,hpU,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_005.2

private theorem checked_HlawkaHalfEta19FacesSecondPart003 : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ))) (realVector ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)]) := by
  have hLQ : ((Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ)) : Fin 4 → ℚ) = (![1/2,0,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector ((Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ)) : Fin 4 → ℚ) = (![1/2,0,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : (![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![1,0,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector (![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![1,0,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_006.1

private theorem checked_HlawkaHalfEta30HigherFacesThirdPart000 : CoveredRange ((11/4 : ℚ) : ℝ) ((16/5 : ℚ) : ℝ) ((3/10 : ℚ) : ℝ) ((27/200 : ℚ) : ℝ) (realVector ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)]) (realVector ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]) := by
  have hLQ : (![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,1,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector (![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] : Fin 4 → ℚ) = (![0,1,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hUQ : (![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![1,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hU : realVector (![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] : Fin 4 → ℚ) = (![1,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((3/10:ℚ):ℝ))=(3/10:ℝ) := by norm_num
  have hc : (((27/200:ℚ):ℝ))=(27/200:ℝ) := by norm_num
  have hpL : (((11/4:ℚ):ℝ))=(11/4:ℝ) := by norm_num
  have hpU : (((16/5:ℚ):ℝ))=(16/5:ℝ) := by norm_num
  simpa only [CoveredRange,hpL,hpU,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_006.2

private theorem joined_HlawkaHalfEta19FacesFirst : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector ![0,0,-1,0]) (realVector ![0,1,1/2,1]) :=
  (covered_rational_split (midpoint := (1/2 : ℚ)) 3
    checked_HlawkaHalfEta19FacesFirstPart000
    checked_HlawkaHalfEta19FacesFirstPart001)

private theorem exact_HlawkaHalfEta19FacesFirst : CoveredBox (19/100:ℝ) (37/500:ℝ) ![0,0,-1,0] ![0,1,1/2,1] := by
  have hL : realVector (![0,0,-1,0] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector (![0,1,1/2,1] : Fin 4 → ℚ) = (![0,1,1/2,1] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using joined_HlawkaHalfEta19FacesFirst

private theorem joined_HlawkaHalfEta19FacesSecond : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector ![0,0,-1,0]) (realVector ![1,0,1/2,1]) :=
  (covered_rational_split (midpoint := (-1/4 : ℚ)) 2
    checked_HlawkaHalfEta19FacesSecondPart000
    (covered_rational_split (midpoint := (1/2 : ℚ)) 0
      checked_HlawkaHalfEta19FacesSecondPart001
      (covered_rational_split (midpoint := (1/8 : ℚ)) 2
        checked_HlawkaHalfEta19FacesSecondPart002
        checked_HlawkaHalfEta19FacesSecondPart003)))

private theorem exact_HlawkaHalfEta19FacesSecond : CoveredBox (19/100:ℝ) (37/500:ℝ) ![0,0,-1,0] ![1,0,1/2,1] := by
  have hL : realVector (![0,0,-1,0] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector (![1,0,1/2,1] : Fin 4 → ℚ) = (![1,0,1/2,1] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using joined_HlawkaHalfEta19FacesSecond

private theorem joined_HlawkaHalfEta19FacesThird : CoveredBox ((19/100 : ℚ) : ℝ) ((37/500 : ℚ) : ℝ) (realVector ![0,1,-1,0]) (realVector ![1,1,1/2,1]) :=
  (covered_rational_split (midpoint := (-1/4 : ℚ)) 2
    (covered_rational_split (midpoint := (1/2 : ℚ)) 3
      checked_HlawkaHalfEta19FacesThirdPart000
      checked_HlawkaHalfEta19FacesThirdPart001)
    (covered_rational_split (midpoint := (1/8 : ℚ)) 2
      checked_HlawkaHalfEta19FacesThirdPart002
      (covered_rational_split (midpoint := (1/2 : ℚ)) 0
        checked_HlawkaHalfEta19FacesThirdPart003
        checked_HlawkaHalfEta19FacesThirdPart004)))

private theorem exact_HlawkaHalfEta19FacesThird : CoveredBox (19/100:ℝ) (37/500:ℝ) ![0,1,-1,0] ![1,1,1/2,1] := by
  have hL : realVector (![0,1,-1,0] : Fin 4 → ℚ) = (![0,1,-1,0] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector (![1,1,1/2,1] : Fin 4 → ℚ) = (![1,1,1/2,1] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((19/100:ℚ):ℝ))=(19/100:ℝ) := by norm_num
  have hc : (((37/500:ℚ):ℝ))=(37/500:ℝ) := by norm_num
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using joined_HlawkaHalfEta19FacesThird

private theorem joined_HlawkaHalfEta30HigherFacesFirst : CoveredRange ((11/4 : ℚ) : ℝ) ((16/5 : ℚ) : ℝ) ((3/10 : ℚ) : ℝ) ((27/200 : ℚ) : ℝ) (realVector ![0,0,-1,0]) (realVector ![0,1,1/2,1]) :=
  checked_HlawkaHalfEta30HigherFacesFirstPart000

private theorem exact_HlawkaHalfEta30HigherFacesFirst : CoveredRange (11/4:ℝ) (16/5:ℝ) (3/10:ℝ) (27/200:ℝ) ![0,0,-1,0] ![0,1,1/2,1] := by
  have hL : realVector (![0,0,-1,0] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector (![0,1,1/2,1] : Fin 4 → ℚ) = (![0,1,1/2,1] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((3/10:ℚ):ℝ))=(3/10:ℝ) := by norm_num
  have hc : (((27/200:ℚ):ℝ))=(27/200:ℝ) := by norm_num
  have hpL : (((11/4:ℚ):ℝ))=(11/4:ℝ) := by norm_num
  have hpU : (((16/5:ℚ):ℝ))=(16/5:ℝ) := by norm_num
  simpa only [CoveredRange,hpL,hpU,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using joined_HlawkaHalfEta30HigherFacesFirst

private theorem joined_HlawkaHalfEta30HigherFacesSecond : CoveredRange ((11/4 : ℚ) : ℝ) ((16/5 : ℚ) : ℝ) ((3/10 : ℚ) : ℝ) ((27/200 : ℚ) : ℝ) (realVector ![0,0,-1,0]) (realVector ![1,0,1/2,1]) :=
  checked_HlawkaHalfEta30HigherFacesSecondPart000

private theorem exact_HlawkaHalfEta30HigherFacesSecond : CoveredRange (11/4:ℝ) (16/5:ℝ) (3/10:ℝ) (27/200:ℝ) ![0,0,-1,0] ![1,0,1/2,1] := by
  have hL : realVector (![0,0,-1,0] : Fin 4 → ℚ) = (![0,0,-1,0] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector (![1,0,1/2,1] : Fin 4 → ℚ) = (![1,0,1/2,1] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((3/10:ℚ):ℝ))=(3/10:ℝ) := by norm_num
  have hc : (((27/200:ℚ):ℝ))=(27/200:ℝ) := by norm_num
  have hpL : (((11/4:ℚ):ℝ))=(11/4:ℝ) := by norm_num
  have hpU : (((16/5:ℚ):ℝ))=(16/5:ℝ) := by norm_num
  simpa only [CoveredRange,hpL,hpU,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using joined_HlawkaHalfEta30HigherFacesSecond

private theorem joined_HlawkaHalfEta30HigherFacesThird : CoveredRange ((11/4 : ℚ) : ℝ) ((16/5 : ℚ) : ℝ) ((3/10 : ℚ) : ℝ) ((27/200 : ℚ) : ℝ) (realVector ![0,1,-1,0]) (realVector ![1,1,1/2,1]) :=
  checked_HlawkaHalfEta30HigherFacesThirdPart000

private theorem exact_HlawkaHalfEta30HigherFacesThird : CoveredRange (11/4:ℝ) (16/5:ℝ) (3/10:ℝ) (27/200:ℝ) ![0,1,-1,0] ![1,1,1/2,1] := by
  have hL : realVector (![0,1,-1,0] : Fin 4 → ℚ) = (![0,1,-1,0] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector (![1,1,1/2,1] : Fin 4 → ℚ) = (![1,1,1/2,1] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (((3/10:ℚ):ℝ))=(3/10:ℝ) := by norm_num
  have hc : (((27/200:ℚ):ℝ))=(27/200:ℝ) := by norm_num
  have hpL : (((11/4:ℚ):ℝ))=(11/4:ℝ) := by norm_num
  have hpU : (((16/5:ℚ):ℝ))=(16/5:ℝ) := by norm_num
  simpa only [CoveredRange,hpL,hpU,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using joined_HlawkaHalfEta30HigherFacesThird

private theorem full_HlawkaHalfEta19Faces : CoveredBox (19/100:ℝ) (37/500:ℝ) ![0,0,-1,0] ![1,1,1/2,1] :=
  coveredBox_of_weight_faces (by norm_num) (by norm_num) exact_HlawkaHalfEta19FacesFirst exact_HlawkaHalfEta19FacesSecond exact_HlawkaHalfEta19FacesThird

private theorem full_HlawkaHalfEta30HigherFaces : CoveredRange (11/4:ℝ) (16/5:ℝ) (3/10:ℝ) (27/200:ℝ) ![0,0,-1,0] ![1,1,1/2,1] :=
  coveredRange_of_weight_faces (by norm_num) (by norm_num) (by norm_num) exact_HlawkaHalfEta30HigherFacesFirst exact_HlawkaHalfEta30HigherFacesSecond exact_HlawkaHalfEta30HigherFacesThird

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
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
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p))
      ∧ (∀ p ∈ Set.Icc (11/4:ℝ) (16/5), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/10
      let c : ℝ := 27/200
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p)) := by
  constructor
  · simpa only [CoveredBox,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using full_HlawkaHalfEta19Faces
  · simpa only [CoveredRange,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using full_HlawkaHalfEta30HigherFaces

#print axioms solution
