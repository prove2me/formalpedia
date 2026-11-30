-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T16:02:15.79823+00:00
-- url     : https://prove2.me/submissions/0de9d4ac-e593-47ab-b23f-b9f50eff34e1

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set

namespace HlawkaSeamWingChart2Analytic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

noncomputable def beta0 (h t : ℝ) : ℝ := -239/500-(227/250)*t+(3277/1000)*h
noncomputable def beta1 (h t : ℝ) : ℝ := 213/500+(713/500)*t-(3237/1000)*h
noncomputable def betaLower (t : ℝ) : ℝ := 263/250-(259/500)*t-2/275
noncomputable def alphaLower (t : ℝ) : ℝ := beta0 (3/50) t*(t/(47/50))
noncomputable def tangentLower (v t : ℝ) : ℝ := (24/7)*v^5*(t/(47/25))-(10/7)*v^12
noncomputable def quadratic (t s : ℝ) : ℝ := betaLower t-1+(19/12+alphaLower t)*s-(7/12)*s^2

theorem criticalExponent : (19/12:ℝ)≤Real.log 3/Real.log 2 ∧ Real.log 3/Real.log 2≤2 := by
  have h := Real.log_pos (show (1:ℝ)<2 by norm_num)
  constructor
  · have H := (Real.log_le_log_iff (by positivity : (0:ℝ)<(2:ℝ)^19)
      (by positivity : (0:ℝ)<(3:ℝ)^12)).2 (by norm_num)
    rw [Real.log_pow,Real.log_pow] at H
    norm_num only [Nat.cast_ofNat] at H
    exact (le_div_iff₀ h).2 (by linarith only [H])
  · have H := (Real.log_le_log_iff (by norm_num : (0:ℝ)<3)
      (by positivity : (0:ℝ)<(2:ℝ)^2)).2 (by norm_num)
    rw [Real.log_pow] at H
    norm_num only [Nat.cast_ofNat] at H
    exact (div_le_iff₀ h).2 H

private theorem tangent_rpow {u v : ℝ} (hu : 0≤u) (hv : 0<v) :
    (12/7)*v^5*u-(5/7)*v^12≤u^(12/7:ℝ) := by
  let z := u/v^7-1
  have hz : -1≤z := by
    have H := div_nonneg hu (pow_nonneg hv.le 7)
    dsimp [z]
    linarith only [H]
  have H := one_add_mul_self_le_rpow_one_add hz (by norm_num : (1:ℝ)≤12/7)
  have G := mul_le_mul_of_nonneg_left H (pow_nonneg hv.le 12)
  have E : v^12*(1+(12/7)*z)=(12/7)*v^5*u-(5/7)*v^12 := by
    dsimp [z]
    field_simp [hv.ne'] <;> ring
  have hV : (v^7)^(12/7:ℝ)=v^12 := by
    rw [←Real.rpow_natCast v 7,←Real.rpow_mul hv.le,
      show ((7:ℕ):ℝ)*(12/7)=((12:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have F : v^12*(1+z)^(12/7:ℝ)=u^(12/7:ℝ) := by
    rw [←hV,←Real.mul_rpow (pow_nonneg hv.le 7) (by linarith only [hz] : 0≤1+z)]
    congr 1
    dsimp [z]
    field_simp [hv.ne'] <;> ring
  rw [E,F] at G
  exact G

private theorem complement_rpow {q s : ℝ} (hq : (19/12:ℝ)≤q) (hq₂ : q≤2)
    (hs : 0≤s) (hs₁ : s≤1) :
    (1-s)^q≤1-(19/12)*s+(7/12)*s^2 := by
  have H := rpow_one_add_le_one_add_mul_self (show -1≤ -s by linarith only [hs₁])
    (show 0≤q-1 by linarith only [hq]) (show q-1≤1 by linarith only [hq₂])
  have G := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hs₁)
  have E : (1-s)^q=(1-s)*(1+(-s))^(q-1) := by
    calc
      _ = (1-s)^(1+(q-1)) := congrArg (fun r : ℝ => (1-s)^r) (by ring)
      _ = _ := by rw [Real.rpow_add_of_nonneg (sub_nonneg.mpr hs₁) (by norm_num)
                      (by linarith only [hq]),Real.rpow_one,sub_eq_add_neg]
  have J := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) hs) (sub_nonneg.mpr hs₁)
  rw [E]
  nlinarith only [G,J]

private theorem lower_squares {p x y t h v : ℝ} (hp : 1≤p) (hp' : p≤12/7)
    (hx : 0≤x) (hy : 0≤y) (ht : 0≤t) (ht' : t≤1/2) (hh : 3/50≤h) (hh' : h<1)
    (hxy : t/(1-h)≤x+y) (hv : 0<v) : tangentLower v t≤x^p+y^p := by
  let u := t/(47/25)
  have hu : 0≤u := div_nonneg ht (by norm_num)
  have hu' : u≤1 := (div_le_one (by norm_num : (0:ℝ)<47/25)).2 (by linarith only [ht'])
  have hm : u≤(x+y)/2 := by
    have H := div_le_div_of_nonneg_left ht (show 0<1-h by linarith only [hh'])
      (show 1-h≤47/50 by linarith only [hh])
    have G := H.trans hxy
    dsimp [u]
    linarith only [G]
  have J := (convexOn_rpow hp).2 (show x∈Ici (0:ℝ) from hx) (show y∈Ici (0:ℝ) from hy)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  have J' : ((x+y)/2)^p≤(x^p+y^p)/2 := by
    simpa only [smul_eq_mul,show (1/2:ℝ)*x+(1/2:ℝ)*y=(x+y)/2 by ring,
      show (1/2:ℝ)*x^p+(1/2:ℝ)*y^p=(x^p+y^p)/2 by ring] using J
  have K := (tangent_rpow hu hv).trans ((Real.rpow_le_rpow_of_exponent_ge' hu hu'
      (by linarith only [hp]) hp').trans ((Real.rpow_le_rpow hu hm (by linarith only [hp])).trans J'))
  dsimp [tangentLower,u] at *
  linarith only [K]

private theorem quadratic_positive {t s l : ℝ}
    (hl : l<1) (hls : l≤s) (hs : s≤1)
    (hL : 0<quadratic t l) (hR : 0<quadratic t 1) :
    0<quadratic t s := by
  let z := (s-l)/(1-l)
  have hz : 0≤z := div_nonneg (sub_nonneg.mpr hls) (sub_nonneg.mpr hl.le)
  have hz' : z≤1 := (div_le_one (sub_pos.mpr hl)).2 (by linarith only [hs])
  have hEq : s=(1-z)*l+z := by
    dsimp [z]
    field_simp [sub_ne_zero.mpr hl.ne'] <;> ring
  have F : quadratic t s=(1-z)*quadratic t l+z*quadratic t 1+
      (7/12)*z*(1-z)*(1-l)^2 := by
    conv_lhs => rw [hEq]
    unfold quadratic
    ring
  have hZ : 0≤1-z := sub_nonneg.mpr hz'
  have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (quadratic t l) (quadratic t 1)) hZ)
    (mul_le_mul_of_nonneg_left (min_le_right (quadratic t l) (quadratic t 1)) hz)
  have hM : 0<min (quadratic t l) (quadratic t 1) := lt_min hL hR
  rw [F]
  nlinarith only [H,hM,(show 0≤(7/12:ℝ)*z*(1-z)*(1-l)^2 by positivity)]

theorem bernstein_positive {z a b c d : ℝ} (hz : 0≤z) (hz' : z≤1)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    0<a*(1-z)^3+3*b*z*(1-z)^2+3*c*z^2*(1-z)+d*z^3 := by
  let m := min a (min b (min c d))
  have hm : 0<m := lt_min ha (lt_min hb (lt_min hc hd))
  have hz₁ := sub_nonneg.mpr hz'
  have hA : m≤a := min_le_left _ _
  have hB : m≤b := (min_le_right _ _).trans (min_le_left _ _)
  have hC : m≤c := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hD : m≤d := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have J := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hA (pow_nonneg hz₁ 3))
    (mul_le_mul_of_nonneg_right hB (show 0≤3*z*(1-z)^2 by positivity)))
    (mul_le_mul_of_nonneg_right hC (show 0≤3*z^2*(1-z) by positivity)))
    (mul_le_mul_of_nonneg_right hD (pow_nonneg hz 3))
  nlinarith only [J,hm]

theorem chart_margin {q h t s v : ℝ} (hq : (19/12:ℝ)≤q) (hq₂ : q≤2)
    (hh : 3/50≤h) (hh' : h≤2/11) (ht : 13/100≤t) (ht' : t≤1/2)
    (hs : 0≤s) (hs' : s≤1) (hht : h≤t) (hv : 0<v)
    (hL : tangentLower v t<1) (hQ : 0<quadratic t (tangentLower v t)) :
    let p := 1/(q-1)
    let x := s*t/(1-h)
    let y := (1-s)*t/(1-t)
    0<1-beta0 h t-beta1 h t+beta0 h t*x^(p+1)+beta1 h t*y^(p+1)-|x^p+y^p-1|^q := by
  let p := 1/(q-1)
  let x := s*t/(1-h)
  let y := (1-s)*t/(1-t)
  let a := beta0 h t
  let b := beta1 h t
  let S := x^p+y^p
  change 0<1-a-b+a*x^(p+1)+b*y^(p+1)-|S-1|^q
  have hq₀ : 0<q-1 := by linarith only [hq]
  have hp : 1≤p := (le_div_iff₀ hq₀).2 (by linarith only [hq₂])
  have hp' : p≤12/7 := (div_le_iff₀ hq₀).2 (by linarith only [hq])
  have ht₀ : 0≤t := by linarith only [ht]
  have hH : 0<1-h := by linarith only [hh']
  have hT : 0<1-t := by linarith only [ht']
  let k := t/(1-h)
  have hk : 0≤k := div_nonneg ht₀ hH.le
  have hk₁ : k≤1 := (div_le_one hH).2 (by linarith only [hh',ht'])
  have hY : t/(1-t)≤1 := (div_le_one hT).2 (by linarith only [ht'])
  have hX : x=s*k := by dsimp [x,k]; ring
  have hY' : y=(1-s)*(t/(1-t)) := by dsimp [y]; ring
  have hx : 0≤x := by rw [hX]; exact mul_nonneg hs hk
  have hy : 0≤y := by rw [hY']; exact mul_nonneg (sub_nonneg.mpr hs') (div_nonneg ht₀ hT.le)
  have hx' : x≤s := by rw [hX]; exact mul_le_of_le_one_right hs hk₁
  have hy' : y≤1-s := by rw [hY']; exact mul_le_of_le_one_right (sub_nonneg.mpr hs') hY
  have xk : x≤k := by rw [hX]; exact mul_le_of_le_one_left hk hs'
  have m : (1-s)*k≤y := by
    rw [hY']
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht₀ hT (sub_le_sub_left hht 1))
      (sub_nonneg.mpr hs')
  have hxy : k≤x+y := by rw [hX]; nlinarith only [m]
  have hS : 0≤S := add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
  have hS₁ : S≤1 := by
    have X := (Real.rpow_le_self_of_le_one hx (hx'.trans hs') hp).trans hx'
    have Y := (Real.rpow_le_self_of_le_one hy (hy'.trans (by linarith only [hs])) hp).trans hy'
    dsimp [S]
    linarith only [X,Y]
  have low := lower_squares hp hp' hx hy ht₀ ht' hh (by linarith only [hH]) hxy hv
  have ha : a≤0 := by dsimp [a,beta0]; linarith only [hh',ht]
  have hb : 0≤b := by dsimp [b,beta1]; linarith only [hh',ht]
  have ba : betaLower t≤1-a-b := by dsimp [a,b,beta0,beta1,betaLower]; linarith only [hh']
  have ca : alphaLower t≤a*k := by
    have H := mul_nonneg (sub_nonneg.mpr hh)
      (show 0≤(3277/1000:ℝ)-239/500-(227/250)*t by linarith only [ht'])
    have A := (div_le_div_iff₀ (by norm_num : (0:ℝ)<47/50) hH).2
      (show beta0 (3/50) t*(1-h)≤a*(47/50) by
        dsimp [a,beta0]
        nlinarith only [H])
    dsimp [k,alphaLower]
    simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right A ht₀
  have ca₀ : -(2/5:ℝ)≤alphaLower t := by
    have B := mul_le_mul_of_nonneg_right
      (show -(3/4:ℝ)≤beta0 (3/50) t by dsimp [beta0]; linarith only [ht'])
      (show 0≤t/(47/50:ℝ) by positivity)
    have C := mul_le_mul_of_nonpos_left (show t/(47/50:ℝ)≤25/47 by linarith only [ht'])
      (show -(3/4:ℝ)≤0 by norm_num)
    dsimp [alphaLower]
    linarith only [B,C]
  have endQ : 0<quadratic t 1 := by
    have B : (3/4:ℝ)≤betaLower t := by dsimp [betaLower]; linarith only [ht']
    unfold quadratic
    linarith only [B,ca₀]
  have H := quadratic_positive hL (show tangentLower v t≤S from low) hS₁ hQ endQ
  have row0 : alphaLower t*S≤a*x^(p+1) := by
    have hA := mul_nonpos_of_nonpos_of_nonneg ha hk
    have hxPow : x^p≤S := by dsimp [S]; linarith only [Real.rpow_nonneg hy p]
    have hGrow := mul_le_mul_of_nonpos_left hxPow hA
    have hXpow := mul_le_mul_of_nonpos_left xk (mul_nonpos_of_nonpos_of_nonneg ha (Real.rpow_nonneg hx p))
    have hC := mul_le_mul_of_nonneg_right ca hS
    rw [Real.rpow_add_of_nonneg hx (by linarith only [hp]) (by norm_num),Real.rpow_one]
    nlinarith only [hGrow,hC,hXpow]
  have row1 : 0≤b*y^(p+1) := mul_nonneg hb (Real.rpow_nonneg hy _)
  have G := complement_rpow hq hq₂ hS hS₁
  rw [abs_of_nonpos (sub_nonpos.mpr hS₁),neg_sub]
  unfold quadratic at H
  linarith only [H,ba,row0,row1,G]

end HlawkaSeamWingChart2Analytic

namespace HlawkaSeamWingChart2Analytic

private theorem region_0 {t : ℝ} (hlo : 13/100≤t) (hhi : t≤7/40) :
    tangentLower (7/10:ℝ) t<1 ∧ 0<quadratic t (tangentLower (7/10:ℝ) t) := by
  let z := (t-(13/100:ℝ))/(9/200:ℝ)
  have hz : 0≤z := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hz' : z≤1 := (div_le_one (by norm_num : (0:ℝ)<9/200)).2 (by linarith only [hhi])
  refine ⟨?_,?_⟩
  · norm_num [tangentLower]
    linarith only [hhi]
  · have h : quadratic t (tangentLower (7/10:ℝ) t)=
      (22819226812899437021781443/2915880000000000000000000000:ℝ)*(1-z)^3+3*(19851550219226316461781443/2915880000000000000000000000:ℝ)*z*(1-z)^2+3*(16405745853347737295781443/2915880000000000000000000000:ℝ)*z^2*(1-z)+(12403143428029699523781443/2915880000000000000000000000:ℝ)*z^3 := by
      unfold z quadratic betaLower alphaLower beta0 tangentLower
      ring
    rw [h]
    exact bernstein_positive hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem region_1 {t : ℝ} (hlo : 7/40≤t) (hhi : t≤11/50) :
    tangentLower (18/25:ℝ) t<1 ∧ 0<quadratic t (tangentLower (18/25:ℝ) t) := by
  let z := (t-(7/40:ℝ))/(9/200:ℝ)
  have hz : 0≤z := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hz' : z≤1 := (div_le_one (by norm_num : (0:ℝ)<9/200)).2 (by linarith only [hhi])
  refine ⟨?_,?_⟩
  · norm_num [tangentLower]
    linarith only [hhi]
  · have h : quadratic t (tangentLower (18/25:ℝ) t)=
      (73859873593889448832352174790063977/16457306628581136465072631835937500000:ℝ)*(1-z)^3+3*(1597020497904348453045891739280370647/386746705771656706929206848144531250000:ℝ)*z*(1-z)^2+3*(2744145634656329043188991304488475669/773493411543313413858413696289062500000:ℝ)*z^2*(1-z)+(524425652678299484064973244518115011/193373352885828353464603424072265625000:ℝ)*z^3 := by
      unfold z quadratic betaLower alphaLower beta0 tangentLower
      ring
    rw [h]
    exact bernstein_positive hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem region_2 {t : ℝ} (hlo : 11/50≤t) (hhi : t≤57/200) :
    tangentLower (3/4:ℝ) t<1 ∧ 0<quadratic t (tangentLower (3/4:ℝ) t) := by
  let z := (t-(11/50:ℝ))/(13/200:ℝ)
  have hz : 0≤z := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hz' : z≤1 := (div_le_one (by norm_num : (0:ℝ)<13/200)).2 (by linarith only [hhi])
  refine ⟨?_,?_⟩
  · norm_num [tangentLower]
    linarith only [hhi]
  · have h : quadratic t (tangentLower (3/4:ℝ) t)=
      (59559157062289508749/21373626434663219200000:ℝ)*(1-z)^3+3*(14446805998660901029/3590769241023420825600:ℝ)*z*(1-z)^2+3*(2063229763471436679313/448846155127927603200000:ℝ)*z^2*(1-z)+(3754951777494840213/854945057386528768000:ℝ)*z^3 := by
      unfold z quadratic betaLower alphaLower beta0 tangentLower
      ring
    rw [h]
    exact bernstein_positive hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem region_3 {t : ℝ} (hlo : 57/200≤t) (hhi : t≤7/20) :
    tangentLower (39/50:ℝ) t<1 ∧ 0<quadratic t (tangentLower (39/50:ℝ) t) := by
  let z := (t-(57/200:ℝ))/(13/200:ℝ)
  have hz : 0≤z := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hz' : z≤1 := (div_le_one (by norm_num : (0:ℝ)<13/200)).2 (by linarith only [hhi])
  refine ⟨?_,?_⟩
  · norm_num [tangentLower]
    linarith only [hhi]
  · have h : quadratic t (tangentLower (39/50:ℝ) t)=
      (1524766821065814096467794190369724553029447/405533313751220703125000000000000000000000000:ℝ)*(1-z)^3+3*(1089563675784946582999865852308765879869763/173799991607666015625000000000000000000000000:ℝ)*z*(1-z)^2+3*(9507268713976046379061316114631517409088341/1216599941253662109375000000000000000000000000:ℝ)*z^2*(1-z)+(3348445928054326946715107932589880803029447/405533313751220703125000000000000000000000000:ℝ)*z^3 := by
      unfold z quadratic betaLower alphaLower beta0 tangentLower
      ring
    rw [h]
    exact bernstein_positive hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem region_4 {t : ℝ} (hlo : 7/20≤t) (hhi : t≤17/40) :
    tangentLower (4/5:ℝ) t<1 ∧ 0<quadratic t (tangentLower (4/5:ℝ) t) := by
  let z := (t-(7/20:ℝ))/(3/40:ℝ)
  have hz : 0≤z := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hz' : z≤1 := (div_le_one (by norm_num : (0:ℝ)<3/40)).2 (by linarith only [hhi])
  refine ⟨?_,?_⟩
  · norm_num [tangentLower]
    linarith only [hhi]
  · have h : quadratic t (tangentLower (4/5:ℝ) t)=
      (140342158732965645821/19465599060058593750000:ℝ)*(1-z)^3+3*(55283478822379101931/5561599731445312500000:ℝ)*z*(1-z)^2+3*(13365581004811754231/1216599941253662109375:ℝ)*z^2*(1-z)+(393346241782898557267/38931198120117187500000:ℝ)*z^3 := by
      unfold z quadratic betaLower alphaLower beta0 tangentLower
      ring
    rw [h]
    exact bernstein_positive hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem region_5 {t : ℝ} (hlo : 17/40≤t) (hhi : t≤1/2) :
    tangentLower (41/50:ℝ) t<1 ∧ 0<quadratic t (tangentLower (41/50:ℝ) t) := by
  let z := (t-(17/40:ℝ))/(3/40:ℝ)
  have hz : 0≤z := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hz' : z≤1 := (div_le_one (by norm_num : (0:ℝ)<3/40)).2 (by linarith only [hhi])
  refine ⟨?_,?_⟩
  · norm_num [tangentLower]
    linarith only [hhi]
  · have h : quadratic t (tangentLower (41/50:ℝ) t)=
      (1663596614491674957963706730588196985872323/173799991607666015625000000000000000000000000:ℝ)*(1-z)^3+3*(13226697129002973960277090211348628901106261/1216599941253662109375000000000000000000000000:ℝ)*z*(1-z)^2+3*(12129653843172089207581923628404097651106261/1216599941253662109375000000000000000000000000:ℝ)*z^2*(1-z)+(1145548369451997687983649288790540735872323/173799991607666015625000000000000000000000000:ℝ)*z^3 := by
      unfold z quadratic betaLower alphaLower beta0 tangentLower
      ring
    rw [h]
    exact bernstein_positive hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem choose_region {τ : ℝ} (ht : 13/100≤τ) (ht' : τ≤1/2) :
    ∃ v,0<v ∧ tangentLower v τ<1 ∧ 0<quadratic τ (tangentLower v τ) := by
  rcases le_total τ (7/40:ℝ) with upper0 | lower1
  · exact ⟨7/10,by norm_num,region_0 ht upper0⟩
  rcases le_total τ (11/50:ℝ) with upper1 | lower2
  · exact ⟨18/25,by norm_num,region_1 lower1 upper1⟩
  rcases le_total τ (57/200:ℝ) with upper2 | lower3
  · exact ⟨3/4,by norm_num,region_2 lower2 upper2⟩
  rcases le_total τ (7/20:ℝ) with upper3 | lower4
  · exact ⟨39/50,by norm_num,region_3 lower3 upper3⟩
  rcases le_total τ (17/40:ℝ) with upper4 | lower5
  · exact ⟨4/5,by norm_num,region_4 lower4 upper4⟩
  exact ⟨41/50,by norm_num,region_5 lower5 ht'⟩

end HlawkaSeamWingChart2Analytic

open HlawkaSeamWingChart2Analytic

theorem solution :
    ∀ h τ t : ℝ, 3/50 ≤ h → h ≤ 2/11 → 13/100 ≤ τ → τ ≤ 1/2 → 0 ≤ t → t ≤ 1 →
      h≤τ → (87/1250)*(2-h)≤τ → ¬(6/53<h ∧ (1/10)*(2-h)<τ) →
      let q := Real.log 3/Real.log 2
      let p := 1/(q-1)
      let a := -239/500-(227/250)*τ+(3277/1000)*h
      let b := 213/500+(713/500)*τ-(3237/1000)*h
      let β : Fin 3 → ℝ := ![a,b,1-a-b]
      let u : Fin 3 → ℝ := ![1-h,1-τ,τ]
      let x := t*u 2/u 0
      let y := (1-t)*u 2/u 1
      0<β 2+β 0*x^(p+1)+β 1*y^(p+1)-|x^p+y^p-1|^q := by 
  intro h τ t hh hh' hτ hτ' ht ht' hSort _ _
  obtain ⟨v,hv,hL,hQ⟩ := choose_region hτ hτ'
  exact chart_margin criticalExponent.1 criticalExponent.2 hh hh' hτ hτ' ht ht' hSort hv hL hQ

#print axioms solution
