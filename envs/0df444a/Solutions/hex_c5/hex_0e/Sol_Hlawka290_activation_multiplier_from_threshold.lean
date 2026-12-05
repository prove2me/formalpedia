-- Prove2me | solution 1 for Hlawka290.activation_multiplier_from_threshold
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T00:32:52.179821+00:00
-- url     : https://prove2.me/submissions/0223cc9b-dbb6-493a-8194-62b3cd99097c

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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Module
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_a8.hex_96.Def_Hlawka290RealMissionGeometry

open Set HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos


private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb


private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le



private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le


theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]


theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel


private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩


theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩






end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false





theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false



theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩




theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))



theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩


theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)


theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section
/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']



/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))


/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]













end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]








end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6







end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4







end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]











end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4



















end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4






end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4





theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht



end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section
namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000


theorem abs_signedNormPower {p : ℝ} (hp : 2<p) (x : ℝ) :
    |signedNormPower p x|=|x|^(p-1) := by
  by_cases hx : x=0
  · simp [signedNormPower,hx,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  unfold signedNormPower
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    _ = |x|^(p-2)*|x|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add (abs_pos.mpr hx)]; congr 1 <;> ring

theorem signedNormPower_of_nonneg {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    signedNormPower p x=x^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonneg : 0≤signedNormPower p x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx
  rwa [abs_of_nonneg nonneg,abs_of_nonneg hx] at H

theorem signedNormPower_of_nonpos {p x : ℝ} (hp : 2<p) (hx : x≤0) :
    signedNormPower p x= -(-x)^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonpos : signedNormPower p x≤0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hx
  rw [abs_of_nonpos nonpos,abs_of_nonpos hx] at H
  linarith only [H]


theorem signedNormPower_mono {p : ℝ} (hp : 2≤p) : Monotone (signedNormPower p) := by
  intro x y hxy
  have ep : 0≤p-2 := sub_nonneg.mpr hp
  by_cases hx : 0≤x
  · have hy := hx.trans hxy
    simp only [signedNormPower,abs_of_nonneg hx,abs_of_nonneg hy]
    exact mul_le_mul (Real.rpow_le_rpow hx hxy ep) hxy hx (Real.rpow_nonneg hy _)
  by_cases hy : y≤0
  · have hx' : x≤0 := hxy.trans hy
    have H := mul_le_mul (Real.rpow_le_rpow (neg_nonneg.mpr hy) (neg_le_neg hxy) ep)
      (neg_le_neg hxy) (neg_nonneg.mpr hy) (Real.rpow_nonneg (neg_nonneg.mpr hx') (p-2))
    simp only [signedNormPower,abs_of_nonpos hx',abs_of_nonpos hy]
    linarith only [H]
  · have hx' := le_of_not_ge hx
    have hy' := le_of_not_ge hy
    unfold signedNormPower
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) _) hx').trans
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg y) _) hy')






end HlawkaSchatten.DiagonalConstruction
end

section
namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000















theorem pair_orbit_cost_eq_deficit {p K : ℝ} (P : PairSignMatrix) :
    hlawkaDeficit p K (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)=
      pairOrbitCost p (2*K-1) P-K*(lpNorm p (P 0)+lpNorm p (P 1)+lpNorm p (P 2)) := by
  have hT : pairOrbitRow P 0+pairOrbitRow P 1+pairOrbitRow P 2=pairOrbitTotal P := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  have h12 : pairOrbitRow P 1+pairOrbitRow P 2=P 0 := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  have h02 : pairOrbitRow P 0+pairOrbitRow P 2=P 1 := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  have h01 : pairOrbitRow P 0+pairOrbitRow P 1=P 2 := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  unfold hlawkaDeficit pairOrbitCost
  rw [hT,h12,h02,h01]
  ring



end HlawkaSchatten.DiagonalConstruction
end

section
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem pairOrbitTotal_smul (c : ℝ) (P : PairSignMatrix) :
    pairOrbitTotal (c • P)=c • pairOrbitTotal P := by
  ext j
  simp only [pairOrbitTotal,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem pairOrbitRow_smul (c : ℝ) (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitRow (c • P) i=c • pairOrbitRow P i := by
  unfold pairOrbitRow
  rw [pairOrbitTotal_smul]
  exact (smul_sub c _ _).symm

theorem pairOrbitCost_smul {p : ℝ} (hp : 0<p) (C c : ℝ) (P : PairSignMatrix) :
    pairOrbitCost p C (c • P) = |c| * pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_smul,pairOrbitTotal_smul,lpNorm_smul hp]
  ring





end HlawkaSchatten.DiagonalConstruction
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false




theorem pairOrbitMass_smul {p : ℝ} (hp : 0<p) (a : ℝ) (P : PairSignMatrix) :
    pairOrbitMass p (a • P)=|a| * pairOrbitMass p P := by
  simp only [pairOrbitMass, Pi.smul_apply, lpNorm_smul hp, Finset.mul_sum]









end HlawkaSchatten.DiagonalConstruction
end

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem pairOrbit_total_eq (P : PairSignMatrix) : total (pairOrbitRow P)=pairOrbitTotal P := by
  rw [total_eq]
  ext j
  simp only [pairOrbitRow,pairOrbitTotal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring





end HlawkaSchatten.MiddlePrimal
end

section
open Set
open scoped Topology
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 2600000



noncomputable def contactRatioGap (p t : ℝ) : ℝ := 2*cyclicA p t-cyclicB p t

noncomputable def contactRatioNumerator (p t : ℝ) : ℝ :=
  cyclicA p t-((3:ℝ)^(1/p)/3)*(2-t)






theorem contactRatioGap_pos {p t : ℝ} (hp : 1<p) (ht : 0≤t) : 0<contactRatioGap p t := by
  unfold contactRatioGap
  linarith only [cyclic_denominator_pos hp ht]

theorem contactRatio_eq {p t : ℝ} (hp : 1<p) (ht₀ : 0≤t) (ht₂ : t≤2) :
    cyclicRatio p t=contactRatioNumerator p t/contactRatioGap p t := by
  unfold cyclicRatio
  rw [abs_of_nonneg (sub_nonneg.mpr ht₂)]
  have numerator : 3*cyclicA p t-(3:ℝ)^(1/p)*(2-t)=3*contactRatioNumerator p t := by
    unfold contactRatioNumerator
    ring
  have denominator : 6*cyclicA p t-3*cyclicB p t=3*contactRatioGap p t := by
    unfold contactRatioGap
    ring
  rw [numerator,denominator]
  field_simp [(contactRatioGap_pos hp ht₀).ne']




end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false

private theorem rpow_chord_upper {m M x r : ℝ} (hm : 0≤m) (hx : m≤x) (hX : x≤M)
    (hmm : m<M) (hr : 1≤r) :
    (M-m)*x^r≤(M-x)*m^r+(x-m)*M^r := by
  let a := (M-x)/(M-m)
  let b := (x-m)/(M-m)
  have hpos := sub_pos.mpr hmm
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr hX) hpos.le
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr hx) hpos.le
  have hab : a+b=1 := by
    dsimp [a,b]
    field_simp
    ring
  have hmix : a • m+b • M=x := by
    simp only [smul_eq_mul,a,b]
    field_simp
    ring
  have H := (convexOn_rpow hr).2 (show m∈Set.Ici 0 from hm)
    (show M∈Set.Ici 0 from hm.trans hmm.le) ha hb hab
  rw [hmix] at H
  simp only [smul_eq_mul] at H
  calc
    (M-m)*x^r ≤ (M-m)*(a*m^r+b*M^r) := mul_le_mul_of_nonneg_left H hpos.le
    _ = (M-x)*m^r+(x-m)*M^r := by
      dsimp [a,b]
      field_simp

private theorem replicated_moment_upper {m M x y r : ℝ} (hm : 0≤m)
    (hx : m≤x) (hX : x≤M) (hy : m≤y) (hY : y≤M)
    (hmm : m<M) (hr : 1≤r) (hS : x+2*y=1) (hT : M+2*m=1) :
    x^r+2*y^r≤M^r+2*m^r := by
  have hpos := sub_pos.mpr hmm
  have hc := rpow_chord_upper hm hx hX hmm hr
  have hd := rpow_chord_upper hm hy hY hmm hr
  suffices (M-m)*(x^r+2*y^r)≤(M-m)*(M^r+2*m^r) by
    exact le_of_mul_le_mul_left this hpos
  have h1 : (M-x)+2*(M-y)=2*(M-m) := by linarith only [hS,hT]
  have h2 : (x-m)+2*(y-m)=M-m := by linarith only [hS,hT]
  calc
    (M-m)*(x^r+2*y^r) ≤ ((M-x)*m^r+(x-m)*M^r)+2*((M-y)*m^r+(y-m)*M^r) := by
      nlinarith only [hc,hd]
    _ = ((M-x)+2*(M-y))*m^r+((x-m)+2*(y-m))*M^r := by ring
    _ = (M-m)*(M^r+2*m^r) := by rw [h1,h2]; ring

private theorem replicated_moment_lower {x y r : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hr : 1≤r) (hS : x+2*y=1) : 3*(1/3:ℝ)^r≤x^r+2*y^r := by
  have H := (convexOn_rpow hr).2 (show x∈Set.Ici 0 from hx)
    (show y∈Set.Ici 0 from hy) (by norm_num : (0:ℝ)≤1/3) (by norm_num : (0:ℝ)≤2/3)
    (by norm_num : (1/3:ℝ)+2/3=1)
  have hmix : (1/3:ℝ) • x+(2/3:ℝ) • y=(1/3:ℝ) := by
    simp only [smul_eq_mul]
    linarith only [hS]
  rw [hmix] at H
  simp only [smul_eq_mul] at H
  linarith only [H]

private theorem cyclic_power_ratios {a b t : ℝ} (ha : 1<a) (hab : a≤b)
    (ht : t∈Set.Icc (1/2:ℝ) 2) :
    (3:ℝ)/((3:ℝ)^(b/a)) ≤ (t^b+2)/(t^a+2)^(b/a) ∧
      (t^b+2)/(t^a+2)^(b/a) ≤ (2*|1-t|^b+(2:ℝ)^b)/(2*|1-t|^a+(2:ℝ)^a)^(b/a) := by
  have ha₀ : 0<a := by linarith only [ha]
  have ht₀ : 0≤t := by linarith only [ht.1]
  let v := t^a
  let w := |1-t|^a
  let u := (2:ℝ)^a
  let A := v+2
  let B := 2*w+u
  have hv : 0≤v := Real.rpow_nonneg ht₀ _
  have hw : 0≤w := Real.rpow_nonneg (abs_nonneg _) _
  have hu₂ : 2≤u := by
    simpa [u] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha.le
  have hu : 0≤u := by linarith only [hu₂]
  have hA : 0<A := by dsimp [A]; linarith only [hv]
  have hB : 0<B := by dsimp [B]; linarith only [hw,hu₂]
  have hAbs1 : |1-t|≤1 := abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht₀]⟩
  have hAbsT : |1-t|≤t := abs_le.mpr ⟨by linarith,by linarith only [ht.1]⟩
  have hw₁ : w≤1 := by simpa [w] using Real.rpow_le_rpow (abs_nonneg _) hAbs1 ha₀.le
  have hwv : w≤v := Real.rpow_le_rpow (abs_nonneg _) hAbsT ha₀.le
  have hwv₂ : w*v≤u := by
    dsimp [w,v,u]
    rw [← Real.mul_rpow (abs_nonneg _) ht₀]
    exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) ht₀)
      ((mul_le_mul_of_nonneg_right hAbs1 ht₀).trans (by simpa using ht.2)) ha₀.le
  have h2w : 2*w≤u*v :=
    (mul_le_mul_of_nonneg_left hwv (by norm_num)).trans (mul_le_mul_of_nonneg_right hu₂ hv)
  have hmV : w/B≤v/A := (div_le_div_iff₀ hB hA).2 (by
    dsimp [A,B]
    nlinarith only [h2w,mul_nonneg hw hv])
  have hmOne : w/B≤1/A := (div_le_div_iff₀ hB hA).2 (by
    dsimp [A,B]
    nlinarith only [hwv₂])
  have hMV : v/A≤u/B := (div_le_div_iff₀ hA hB).2 (by
    dsimp [A,B]
    nlinarith only [hwv₂])
  have hMOne : 1/A≤u/B := (div_le_div_iff₀ hA hB).2 (by
    dsimp [A,B]
    nlinarith only [hw₁,hu₂,mul_nonneg hu hv])
  have hr : 1≤b/a := (le_div_iff₀ ha₀).2 (by simpa using hab)
  have hmeet : w/B<u/B := (div_lt_div_iff_of_pos_right hB).2 (by linarith only [hw₁,hu₂])
  have hS : v/A+2*(1/A)=1 := by dsimp [A]; field_simp
  have hT : u/B+2*(w/B)=1 := by dsimp [B]; field_simp; ring
  have hL := replicated_moment_lower (div_nonneg hv hA.le)
    (one_div_nonneg.mpr hA.le) hr hS
  have hU := replicated_moment_upper (div_nonneg hw hB.le) hmV hMV hmOne hMOne hmeet hr hS hT
  have hMul : a*(b/a)=b := by field_simp
  have hv' : v^(b/a)=t^b := by dsimp [v]; rw [← Real.rpow_mul ht₀,hMul]
  have hw' : w^(b/a)=|1-t|^b := by dsimp [w]; rw [← Real.rpow_mul (abs_nonneg _),hMul]
  have hu' : u^(b/a)=(2:ℝ)^b := by dsimp [u]; rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),hMul]
  rw [Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤3),Real.one_rpow] at hL
  rw [Real.div_rpow hv hA.le, Real.div_rpow (by norm_num : (0:ℝ)≤1) hA.le, Real.one_rpow,hv'] at hL hU
  rw [Real.div_rpow hu hB.le,Real.div_rpow hw hB.le,hw',hu'] at hU
  constructor
  · simpa only [← mul_div_assoc,mul_one,← add_div] using hL
  · simpa only [← mul_div_assoc,mul_one,← add_div,add_comm ((2:ℝ)^b)] using hU

private theorem rpow_from_exponent {a b x : ℝ} (ha : a≠0) (hx : 0≤x) :
    x^b=(x^a)^(b/a) := by
  rw [← Real.rpow_mul hx]
  congr 1
  field_simp

private theorem cyclic_uniform_power {p : ℝ} (hp : 0<p) : ((3:ℝ)^(1/p))^p=3 := by
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤3),one_div_mul_cancel hp.ne',Real.rpow_one]

private theorem cyclic_pair_pos (p t : ℝ) : 0<cyclicB p t := by
  unfold cyclicB
  positivity

private theorem cyclic_normalized_comparisons {a b t : ℝ} (ha : 1<a) (hab : a≤b)
    (ht : t∈Set.Icc (1/2:ℝ) 2) :
    (3:ℝ)^(1/b)/cyclicA b t≤(3:ℝ)^(1/a)/cyclicA a t ∧
      cyclicB a t/cyclicA a t≤cyclicB b t/cyclicA b t := by
  have ha₀ : 0<a := by linarith only [ha]
  have hb₀ : 0<b := ha₀.trans_le hab
  have ht₀ : 0≤t := by linarith only [ht.1]
  have hAa := cyclicA_pos (p:=a) ht₀
  have hAb := cyclicA_pos (p:=b) ht₀
  have hBa := cyclic_pair_pos a t
  have hBb := cyclic_pair_pos b t
  have hCa : 0<(3:ℝ)^(1/a) := by positivity
  have hCb : 0<(3:ℝ)^(1/b) := by positivity
  have hARow : (cyclicA b t/cyclicA a t)^b=(t^b+2)/(t^a+2)^(b/a) := by
    have hAden : (cyclicA a t)^b=(t^a+2)^(b/a) := by
      rw [rpow_from_exponent ha₀.ne' hAa.le,cyclicA_rpow ha₀ ht₀]
    rw [Real.div_rpow hAb.le hAa.le,cyclicA_rpow hb₀ ht₀,hAden]
  have hBPair : (cyclicB b t/cyclicB a t)^b=
      (2*|1-t|^b+(2:ℝ)^b)/(2*|1-t|^a+(2:ℝ)^a)^(b/a) := by
    have hBden : (cyclicB a t)^b=(2*|1-t|^a+(2:ℝ)^a)^(b/a) := by
      rw [rpow_from_exponent ha₀.ne' hBa.le,cyclicB_rpow ha₀]
    rw [Real.div_rpow hBb.le hBa.le,cyclicB_rpow hb₀,hBden]
  have hCUniform : ((3:ℝ)^(1/b)/(3:ℝ)^(1/a))^b=3/(3:ℝ)^(b/a) := by
    have hCden : ((3:ℝ)^(1/a))^b=(3:ℝ)^(b/a) := by
      rw [rpow_from_exponent ha₀.ne' hCa.le,cyclic_uniform_power ha₀]
    rw [Real.div_rpow hCb.le hCa.le,cyclic_uniform_power hb₀,hCden]
  have hP := cyclic_power_ratios ha hab ht
  have hCtoA := (Real.rpow_le_rpow_iff (div_nonneg hCb.le hCa.le)
    (div_nonneg hAb.le hAa.le) hb₀).1 (by rw [hCUniform,hARow]; exact hP.1)
  have hAtoB := (Real.rpow_le_rpow_iff (div_nonneg hAb.le hAa.le)
    (div_nonneg hBb.le hBa.le) hb₀).1 (by rw [hARow,hBPair]; exact hP.2)
  constructor
  · apply (div_le_div_iff₀ hAb hAa).2
    have H := (div_le_div_iff₀ hCa hAa).1 hCtoA
    simpa only [mul_comm] using H
  · apply (div_le_div_iff₀ hAa hAb).2
    have H := (div_le_div_iff₀ hAa hBa).1 hAtoB
    simpa only [mul_comm] using H

private theorem cyclic_normalized_denominator {p t : ℝ} (hp : 1<p) (ht : 0≤t) :
    0<2-cyclicB p t/cyclicA p t :=
  sub_pos.mpr ((div_lt_iff₀ (cyclicA_pos ht)).2 (by linarith only [cyclic_denominator_pos hp ht]))

private theorem cyclic_normalized_numerator {p t : ℝ} (hp : 1<p) (ht : t∈Set.Icc (1/2:ℝ) 2) :
    0≤1-((3:ℝ)^(1/p)/cyclicA p t)*(|2-t|/3) := by
  have hp₀ : 0<p := by linarith only [hp]
  have ht₀ : 0≤t := by linarith only [ht.1]
  have hA := cyclicA_pos (p:=p) ht₀
  have hPow : (2:ℝ)≤(2:ℝ)^p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp.le
  have hMain : (3:ℝ)^(1/p)≤2*cyclicA p t := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp₀).1
    rw [cyclic_uniform_power hp₀,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hA.le,cyclicA_rpow hp₀ ht₀]
    calc
      (3:ℝ)≤2*2 := by norm_num
      _≤(2:ℝ)^p*(t^p+2) := mul_le_mul hPow
        (by linarith only [Real.rpow_nonneg ht₀ p]) (by norm_num) (by positivity)
  have hDist : |2-t|≤3/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [ht.1]
  apply sub_nonneg.mpr
  rw [div_mul_div_comm]
  apply (div_le_iff₀ (by positivity)).2
  have H := mul_le_mul hMain hDist (abs_nonneg _) (by positivity)
  linarith only [H]

private theorem cyclic_normalized_ratio {p t : ℝ} (hp : 1<p) (ht : 0≤t) :
    cyclicRatio p t=
      (1-((3:ℝ)^(1/p)/cyclicA p t)*(|2-t|/3))/(2-cyclicB p t/cyclicA p t) := by
  have hA := cyclicA_pos (p:=p) ht
  have hD := cyclic_denominator_pos hp ht
  have hD' : 0<2*cyclicA p t-cyclicB p t := by linarith only [hD]
  have hDEq : 6*cyclicA p t-3*cyclicB p t=3*(2*cyclicA p t-cyclicB p t) := by ring
  have hNormD : 2-cyclicB p t/cyclicA p t=(2*cyclicA p t-cyclicB p t)/cyclicA p t := by
    field_simp [hA.ne'] <;> ring
  have hNormN : 1-((3:ℝ)^(1/p)/cyclicA p t)*(|2-t|/3)=
      (3*cyclicA p t-(3:ℝ)^(1/p)*|2-t|)/(3*cyclicA p t) := by
    field_simp [hA.ne'] <;> ring
  rw [cyclicRatio,hDEq,hNormD,hNormN]
  field_simp [hA.ne',hD'.ne'] <;> ring

theorem cyclicRatio_monotone_exponent {a b t : ℝ} (ha : 1<a) (hab : a≤b)
    (ht : t∈Set.Icc (1/2:ℝ) 2) : cyclicRatio a t≤cyclicRatio b t := by
  have hb := ha.trans_le hab
  have ht₀ : 0≤t := by linarith only [ht.1]
  obtain ⟨hC,hB⟩ := cyclic_normalized_comparisons ha hab ht
  rw [cyclic_normalized_ratio ha ht₀,cyclic_normalized_ratio hb ht₀]
  have hDist : 0≤|2-t|/3 := by positivity
  have hNum := sub_le_sub_left (mul_le_mul_of_nonneg_right hC hDist) (1:ℝ)
  have hDen := sub_le_sub_left hB (2:ℝ)
  exact (div_le_div_of_nonneg_right hNum (cyclic_normalized_denominator ha ht₀).le).trans
    (div_le_div_of_nonneg_left ((cyclic_normalized_numerator ha ht).trans hNum)
      (cyclic_normalized_denominator hb ht₀) hDen)

theorem cyclicConstant_monotone_exponent {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    cyclicConstant a≤cyclicConstant b := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained ha
  rw [← he]
  exact (cyclicRatio_monotone_exponent ha hab ht).trans (cyclicRatio_le_constant (ha.trans_le hab) ht)


end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal






noncomputable def activationKAtOne (p : ℝ) : ℝ :=
  (2*(3:ℝ)^(1/p))/(3*(2*(3:ℝ)^(1/p)-2))




theorem activationKAtOne_eq {p : ℝ} (hp : 1 < p) : activationKAtOne p = cyclicRatio p 1 := by
  rw [contactRatio_eq hp zero_le_one one_le_two]
  have hB : cyclicB p 1 = 2 := by
    unfold cyclicB
    have h := (zero_lt_one.trans hp).ne'
    rw [sub_self,abs_zero,Real.zero_rpow h,mul_zero,zero_add,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_one_div_cancel h,Real.rpow_one]
  have hA : cyclicA p 1 = (3:ℝ)^(1/p) := by norm_num [cyclicA]
  have gap := (contactRatioGap_pos (t := 1) hp zero_le_one).ne'
  simp only [contactRatioGap,hA,hB] at gap
  unfold activationKAtOne contactRatioNumerator contactRatioGap
  rw [hA,hB]
  field_simp [gap]
  <;> ring


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem lpNorm_lower_exponent_bound_three {r p : ℝ} (hr : 0<r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm r v≤(3:ℝ)^(1/r-1/p)*lpNorm p v := by
  have hp := hr.trans_le hrp
  have hRatio : 1≤p/r := (le_div_iff₀ hr).mpr (by simpa using hrp)
  have hProduct : r*(p/r)=p := by field_simp
  have hS := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i ↦ ‖v i‖^r) hRatio
    (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (v i)) _)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ←Real.rpow_mul (norm_nonneg _),hProduct] at hS
  rw [←lpNorm_rpow hr,←lpNorm_rpow hp,←Real.rpow_mul (lpNorm_nonneg r v),hProduct] at hS
  have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg r v) _) hS
    (show 0≤1/p by positivity)
  have inverse : p*(1/p)=1 := by field_simp
  have loss : (p/r-1)*(1/p)=1/r-1/p := by field_simp
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpNorm_nonneg p v) _),
    ←Real.rpow_mul (lpNorm_nonneg r v),
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (show (0:ℝ)≤3 by norm_num),
    inverse,loss,Real.rpow_one,Real.rpow_one] at hRoot

theorem lpNorm_decreases_exponent_three {r p : ℝ} (hr : 1≤r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm p v≤lpNorm r v := by
  have hr₀ := zero_lt_one.trans_le hr
  have hp := hr₀.trans_le hrp
  by_cases zero : v=0
  · rw [zero,lpNorm_zero hp,lpNorm_zero hr₀]
  have hN := lpNorm_pos hr₀ zero
  have hBound (j : Fin 3) : ‖v j‖/lpNorm r v≤1 := (div_le_one hN).mpr (norm_apply_le_lpNorm hr v j)
  have mass : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^r)=1 := by
    simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hr₀]
    exact div_self (Real.rpow_pos_of_pos hN _).ne'
  have bound : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^p)≤1 :=
    (Finset.sum_le_sum (fun j _ ↦ Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (norm_nonneg _) hN.le) (hBound j) hr₀.le hrp)).trans_eq mass
  simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hp] at bound
  have powers := (div_le_one (Real.rpow_pos_of_pos hN p)).mp bound
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p v) hN.le hp).mp powers

/-- Ordinary Hlawka at a lower exponent bounds the pair-mass multiplier for the sharp problem. -/
theorem pairOrbitCost_lower_of_ordinary {r p K q : ℝ} (hr : 1≤r) (hrp : r≤p)
    (hOrdinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (hK : 1≤K) (hq : 0≤q) (P : PairSignMatrix) (hMass : pairOrbitMass p P=1)
    (hTotal : lpNorm p (pairOrbitTotal P)≤q*
      (lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2))) :
    (1+2*(K-1)/(1+q))/(3:ℝ)^(1/r-1/p)≤pairOrbitCost p (2*K-1) P := by
  let S := lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2)
  let T := lpNorm p (pairOrbitTotal P)
  let L := (3:ℝ)^(1/r-1/p)
  have hL : 0<L := by positivity
  have hQ : 0<1+q := by linarith only [hq]
  have ordinary := hOrdinary (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)
  have nonnegative : 0≤hlawkaDeficit r 1 (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2) := by
    unfold hlawkaDeficit
    simp only [tripleGap,pairGapSum,pairGap] at ordinary
    linarith only [ordinary]
  rw [pair_orbit_cost_eq_deficit] at nonnegative
  have mass : pairOrbitMass p P≤pairOrbitMass r P :=
    Finset.sum_le_sum (fun i _ ↦ lpNorm_decreases_exponent_three hr hrp (P i))
  rw [hMass,pairOrbitMass,Fin.sum_univ_three] at mass
  have bound := lpNorm_lower_exponent_bound_three (zero_lt_one.trans_le hr) hrp
  have row0 := bound (pairOrbitRow P 0)
  have row1 := bound (pairOrbitRow P 1)
  have row2 := bound (pairOrbitRow P 2)
  have total := bound (pairOrbitTotal P)
  have compared : 1≤L*(S+T) := by
    simp only [pairOrbitCost] at nonnegative
    change lpNorm r (pairOrbitRow P 0)≤L*lpNorm p (pairOrbitRow P 0) at row0
    change lpNorm r (pairOrbitRow P 1)≤L*lpNorm p (pairOrbitRow P 1) at row1
    change lpNorm r (pairOrbitRow P 2)≤L*lpNorm p (pairOrbitRow P 2) at row2
    change lpNorm r (pairOrbitTotal P)≤L*T at total
    simp only [S,mul_add]
    linarith only [mass,nonnegative,row0,row1,row2,total]
  have sum : 1/L≤S+T := (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using compared)
  have hTS : T≤q*S := hTotal
  have hS : (1/L)/(1+q)≤S := (div_le_iff₀ hQ).mpr (by linarith only [sum,hTS])
  have margin := mul_le_mul_of_nonneg_left hS (show 0≤2*(K-1) by linarith only [hK])
  change (1+2*(K-1)/(1+q))/L≤(2*K-1)*S+T
  calc
    _ = 1/L+2*(K-1)*((1/L)/(1+q)) := by ring
    _ ≤ S+T+2*(K-1)*S := add_le_add sum margin
    _ = _ := by ring

theorem pairOrbitMultiplier_lower_of_ordinary {r p K q κ : ℝ} (hr : 1≤r) (hrp : r≤p)
    (hOrdinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (hK : 1≤K) (hq : 0≤q) (P : PairSignMatrix) (hMass : 0<pairOrbitMass p P)
    (hCost : pairOrbitCost p (2*K-1) P=κ*pairOrbitMass p P)
    (hTotal : lpNorm p (pairOrbitTotal P)≤q*
      (lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2))) :
    (1+2*(K-1)/(1+q))/(3:ℝ)^(1/r-1/p)≤κ := by
  have hp := (zero_lt_one.trans_le hr).trans_le hrp
  let m := pairOrbitMass p P
  let R := m⁻¹ • P
  have positive : 0<m⁻¹ := inv_pos.mpr hMass
  have normalized : pairOrbitMass p R=1 := by
    dsimp only [R]
    rw [pairOrbitMass_smul hp,abs_of_pos positive,inv_mul_cancel₀ hMass.ne']
  have cap : lpNorm p (pairOrbitTotal R)≤q*
      (lpNorm p (pairOrbitRow R 0)+lpNorm p (pairOrbitRow R 1)+lpNorm p (pairOrbitRow R 2)) := by
    simp only [R,pairOrbitTotal_smul,pairOrbitRow_smul,lpNorm_smul hp,abs_of_pos positive]
    have scaled := mul_le_mul_of_nonneg_left hTotal positive.le
    nlinarith only [scaled]
  have bound := pairOrbitCost_lower_of_ordinary hr hrp hOrdinary hK hq R normalized cap
  have cost : pairOrbitCost p (2*K-1) R=κ := by
    rw [show pairOrbitCost p (2*K-1) R = |m⁻¹| * pairOrbitCost p (2*K-1) P from pairOrbitCost_smul hp _ _ _,
      abs_of_pos positive,hCost]
    change m⁻¹*(κ*m)=κ
    field_simp [show m≠0 from hMass.ne']
  exact bound.trans_eq cost


end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxRecDepth 2500






noncomputable def signedCoordinatePower (e x : ℝ) : ℝ :=
  if 0≤x then x^e else -((-x)^e)







end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false


theorem signedCoordinatePower_of_nonneg {e x : ℝ} (hx : 0≤x) :
    signedCoordinatePower e x=x^e := by
  simp only [signedCoordinatePower,if_pos hx]

theorem signedCoordinatePower_of_neg {e x : ℝ} (hx : x<0) :
    signedCoordinatePower e x=-((-x)^e) := by
  simp only [signedCoordinatePower,if_neg (not_le.mpr hx)]








end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option Elab.async false

theorem ordinaryAnchor27095_lt_activation : (5419/2000:ℝ) < Real.log 3 / Real.log (3/2) := by
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3/2))).2
  have integers : (3:ℕ)^3419 < 2^5419 := by decide +kernel
  have powers : (3:ℝ)^3419 < 2^5419 := by exact_mod_cast integers
  have bound : (3/2:ℝ)^5419 < (3:ℝ)^2000 := by
    rw [div_pow, div_lt_iff₀ (by positivity), show (5419:ℕ)=3419+2000 by decide, pow_add]
    simpa only [mul_comm ((3:ℝ)^2000)] using mul_lt_mul_of_pos_right powers (by positivity : 0<(3:ℝ)^2000)
  have h := Real.log_lt_log (show 0<(3/2:ℝ)^5419 by positivity) bound
  rw [Real.log_pow, Real.log_pow] at h
  linarith only [h]










end HlawkaSchatten.DiagonalConstruction
end

section
namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option Elab.async false

noncomputable def cyclicLineDeficit (p K t : ℝ) : ℝ :=
  (2*K-1)*cyclicA p t-K*cyclicB p t+(3:ℝ)^(1/p)*(2-t)/3

noncomputable def cyclicLineSlope (p K t : ℝ) : ℝ :=
  (2*K-1)*(t^(p-1)/(cyclicA p t)^(p-1))-
    K*(2*signedCoordinatePower (p-1) (t-1)/(cyclicB p t)^(p-1))-(3:ℝ)^(1/p)/3

private theorem hasDerivAt_powerNorm {f : ℝ→ℝ} {r t p : ℝ}
    (hp : p≠0) (h : HasDerivAt f (p*r) t) (positive : 0<f t) :
    HasDerivAt (fun u ↦ f u^(1/p)) (r/((f t)^(1/p))^(p-1)) t := by
  have power := h.rpow_const (p:=1/p) (Or.inl positive.ne')
  convert power using 1
  rw [←Real.rpow_mul positive.le, show 1/p-1=-(1/p*(p-1)) by field_simp; ring,
    Real.rpow_neg positive.le]
  field_simp [hp, (Real.rpow_pos_of_pos positive (1/p*(p-1))).ne']

private theorem hasDerivAt_cyclicA_coordinate {p t : ℝ} (hp : 1<p) (ht : 0<t) :
    HasDerivAt (cyclicA p) (t^(p-1)/(cyclicA p t)^(p-1)) t := by
  have deriv := (Real.hasDerivAt_rpow_const (p:=p) (Or.inl ht.ne')).add_const 2
  exact hasDerivAt_powerNorm (zero_lt_one.trans hp).ne' deriv (by positivity)

theorem signedCoordinatePower_rpow_mul {p x : ℝ} (hp : 1<p) :
    signedCoordinatePower (p-1) x=|x|^(p-2)*x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [signedCoordinatePower_of_neg hx,abs_of_neg hx]
    rw [show p-1=(p-2)+1 by ring, Real.rpow_add_one (neg_pos.mpr hx).ne']
    ring
  · subst x
    rw [mul_zero,signedCoordinatePower_of_nonneg (by norm_num),Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · rw [signedCoordinatePower_of_nonneg hx.le,abs_of_pos hx]
    rw [show p-1=(p-2)+1 by ring,Real.rpow_add_one hx.ne']

private theorem hasDerivAt_cyclicB_coordinate {p t : ℝ} (hp : 1<p) :
    HasDerivAt (cyclicB p) (2*signedCoordinatePower (p-1) (t-1)/(cyclicB p t)^(p-1)) t := by
  have step := (hasDerivAt_abs_rpow (t-1) hp).comp t ((hasDerivAt_id t).sub_const 1)
  have h : HasDerivAt (fun u : ℝ ↦ 2*|u-1|^p+(2:ℝ)^p)
      (p*(2*signedCoordinatePower (p-1) (t-1))) t := by
    convert! (step.const_mul 2).add_const ((2:ℝ)^p) using 1
    rw [signedCoordinatePower_rpow_mul hp]
    ring
  have value := hasDerivAt_powerNorm (zero_lt_one.trans hp).ne' h (by positivity)
  have shape : (fun u : ℝ ↦ (2*|u-1|^p+(2:ℝ)^p)^(1/p))=cyclicB p := by
    funext u
    unfold cyclicB
    rw [abs_sub_comm u 1]
  rw [shape,congrFun shape t] at value
  exact value

theorem hasDerivAt_cyclicLineDeficit {p K t : ℝ} (hp : 1<p) (ht : 0<t) :
    HasDerivAt (cyclicLineDeficit p K) (cyclicLineSlope p K t) t := by
  have hA := (hasDerivAt_cyclicA_coordinate hp ht).const_mul (2*K-1)
  have hB := (hasDerivAt_cyclicB_coordinate (t:=t) hp).const_mul K
  have hC := (((hasDerivAt_id t).const_sub 2).const_mul ((3:ℝ)^(1/p))).div_const 3
  unfold cyclicLineDeficit cyclicLineSlope
  convert! (hA.sub hB).add hC using 1 <;> ring

theorem cyclicRatio_le_of_lineDeficit {p K t : ℝ} (hp : 1<p) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (h : 0≤cyclicLineDeficit p K t) : cyclicRatio p t≤K := by
  have hden := cyclic_denominator_pos hp (show 0≤t by linarith only [ht.1])
  rw [cyclicRatio,abs_of_nonneg (sub_nonneg.mpr ht.2),div_le_iff₀ hden]
  unfold cyclicLineDeficit at h
  nlinarith only [h]

private theorem cyclicLineDeficit_continuousOn {p K a b : ℝ} (hp : 1<p) (ha : 0<a) :
    ContinuousOn (cyclicLineDeficit p K) (Set.Icc a b) :=
  fun _ hx ↦ (hasDerivAt_cyclicLineDeficit hp (ha.trans_le hx.1)).continuousAt.continuousWithinAt

theorem cyclicLineDeficit_nonnegative_of_left {p K a b t : ℝ} (hp : 1<p) (ha : 0<a)
    (ht : t∈Set.Icc a b) (slope : ∀ x∈Set.Icc a b, 0≤cyclicLineSlope p K x)
    (hleft : 0≤cyclicLineDeficit p K a) : 0≤cyclicLineDeficit p K t := by
  have ordered := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (cyclicLineDeficit_continuousOn hp (K:=K) ha)
    (fun x hx ↦ (hasDerivAt_cyclicLineDeficit (K:=K) hp (ha.trans_le (interior_subset hx).1)).hasDerivWithinAt)
    (fun x hx ↦ slope x (interior_subset hx))
  exact hleft.trans (ordered ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1)

theorem cyclicLineDeficit_nonnegative_of_right {p K a b t : ℝ} (hp : 1<p) (ha : 0<a)
    (ht : t∈Set.Icc a b) (slope : ∀ x∈Set.Icc a b, cyclicLineSlope p K x≤0)
    (hright : 0≤cyclicLineDeficit p K b) : 0≤cyclicLineDeficit p K t := by
  have ordered := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (cyclicLineDeficit_continuousOn hp (K:=K) ha)
    (fun x hx ↦ (hasDerivAt_cyclicLineDeficit (K:=K) hp (ha.trans_le (interior_subset hx).1)).hasDerivWithinAt)
    (fun x hx ↦ slope x (interior_subset hx))
  exact hright.trans (ordered ht ⟨ht.1.trans ht.2,le_rfl⟩ ht.2)

theorem cyclicLineDeficit_nonnegative_of_midpoint {p K a b t L : ℝ} (hp : 1<p) (ha : 0<a)
    (ht : t∈Set.Icc a b) (hL : 0≤L) (slope : ∀ x∈Set.Icc a b, |cyclicLineSlope p K x|≤L)
    (margin : L*((b-a)/2)≤cyclicLineDeficit p K ((a+b)/2)) : 0≤cyclicLineDeficit p K t := by
  have hm : (a+b)/2∈Set.Icc a b := ⟨by linarith only [ht.1,ht.2],by linarith only [ht.1,ht.2]⟩
  have H (u : ℝ) (hu : u∈Set.Icc a b) := hasDerivAt_cyclicLineDeficit (K:=K) hp (ha.trans_le hu.1)
  have lip := Convex.norm_image_sub_le_of_norm_deriv_le (fun u hu ↦ (H u hu).differentiableAt)
    (fun u hu ↦ by simpa only [Real.norm_eq_abs,(H u hu).deriv] using slope u hu)
    (convex_Icc a b) hm ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at lip
  have dist : |t-(a+b)/2|≤(b-a)/2 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have h := (neg_abs_le (cyclicLineDeficit p K t-cyclicLineDeficit p K ((a+b)/2)))
  have h' := lip.trans (mul_le_mul_of_nonneg_left dist hL)
  linarith only [h,h',margin]


end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private theorem cyclicSlopeBound0 (t : ℝ) (htI : (⟨(1/2:ℚ), (11/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-2409088176079/10000000000000:ℚ), (20658382123/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(764150173557/5000000000000:ℚ), (226406578243/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (1528300347114,1528300347117)) (right:=powerIntervalFromScaled (11/16:ℚ) (3622505251885,3622505251888)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(10764150173557/5000000000000:ℚ), (1476406578243/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13270333099779/10000000000000:ℚ), (3433196517837/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10764150173557/5000000000000:ℚ) (13270333099779,13270333099782)) (right:=powerIntervalFromScaled (1476406578243/625000000000:ℚ) (13732786071345,13732786071348)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(42760577189/1000000000000:ℚ), (1528300347117/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (427605771890,427605771893)) (right:=powerIntervalFromScaled (1/2:ℚ) (1528300347114,1528300347117)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(42760577189/500000000000:ℚ), (1528300347117/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(66287376228401/10000000000000:ℚ), (34244382689429/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20096064089383/10000000000000:ℚ), (10169898612691/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (66287376228401/10000000000000:ℚ) (20096064089383,20096064089386)) (right:=powerIntervalFromScaled (34244382689429/5000000000000:ℚ) (20339797225379,20339797225382)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3056600694229/10000000000000:ℚ), (26345492741/50000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (3056600694229,3056600694232)) (right:=powerIntervalFromScaled (11/16:ℚ) (5269098548197,5269098548200)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(8111439323051/5000000000000:ℚ), (17201538805867/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13270333099779/10000000000000:ℚ) (16222878646102,16222878646105)) (right:=powerIntervalFromScaled (3433196517837/2500000000000:ℚ) (17201538805864,17201538805867)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1776934452623/10000000000000:ℚ), (3247943021177/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/2:ℚ), (-5/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/2 : ℝ)
  have h46 : (⟨(1/2:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/2:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(3056600694229/10000000000000:ℚ), (382075086779/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (3056600694229,3056600694232)) (right:=powerIntervalFromScaled (1/2:ℚ) (3056600694229,3056600694232)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-382075086779/1250000000000:ℚ), (-3056600694229/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/2 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-382075086779/1250000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/16 : ℝ)
  have h58 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(1368338470051/10000000000000:ℚ), (684169235027/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (1368338470051,1368338470054)) (right:=powerIntervalFromScaled (5/16:ℚ) (1368338470051,1368338470054)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-684169235027/5000000000000:ℚ), (-1368338470051/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/16 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-1368338470051/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/2 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-382075086779/1250000000000:ℚ), (-1368338470051/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-382075086779/625000000000:ℚ), (-1368338470051/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(32985253198613/10000000000000:ℚ), (269378360541/80000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20096064089383/10000000000000:ℚ) (32985253198613,32985253198616)) (right:=powerIntervalFromScaled (10169898612691/5000000000000:ℚ) (33672295067622,33672295067625)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-231664183069/1250000000000:ℚ), (-812738464843/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(444411306601/2500000000000:ℚ), (1624621099193/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-370736825449/2000000000000:ℚ), (-162580202507/2000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2590546238939/10000000000000:ℚ), (5102926325631/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-2409088176079/10000000000000:ℚ), (20658382123/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound0 (t : ℝ) (htI : (⟨(19/32:ℚ), (19/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(622333543/20000000000:ℚ), (311166771511/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(13/32:ℚ), (13/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/32:ℚ), (13/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2434814151853/10000000000000:ℚ), (152175884491/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/32:ℚ) (2434814151853,2434814151856)) (right:=powerIntervalFromScaled (19/32:ℚ) (2434814151853,2434814151856)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(22434814151853/10000000000000:ℚ), (1402175884491/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6736924696883/5000000000000:ℚ), (13473849393769/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22434814151853/10000000000000:ℚ) (13473849393766,13473849393769)) (right:=powerIntervalFromScaled (1402175884491/625000000000:ℚ) (13473849393766,13473849393769)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(870622814363/10000000000000:ℚ), (435311407183/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/32:ℚ) (870622814363,870622814366)) (right:=powerIntervalFromScaled (13/32:ℚ) (870622814363,870622814366)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(870622814363/5000000000000:ℚ), (435311407183/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(67173410313347/10000000000000:ℚ), (16793352578339/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4038953820863/2000000000000:ℚ), (20194769104319/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67173410313347/10000000000000:ℚ) (20194769104315,20194769104318)) (right:=powerIntervalFromScaled (16793352578339/2500000000000:ℚ) (20194769104316,20194769104319)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(13479238933523/10000000000000:ℚ), (13479238933527/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(4039761611627/2000000000000:ℚ), (1009940402907/500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-6719569124617/10000000000000:ℚ), (-26248316893/39062500000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(45/32:ℚ), (45/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(21092207688351/10000000000000:ℚ), (5273051922089/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(7030735896117/10000000000000:ℚ), (7030735896119/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(622333543/20000000000:ℚ), (311166771511/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip0 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (1/2 : ℝ)≤t) (hhi : t≤(11/16 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (1/2 : ℝ) (11/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound0 (19/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (622333543/20000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (19/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(1/2 : ℝ)) hi
    (L:=(2409088176079/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound0 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-2409088176079/10000000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(20658382123/2000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((1/2 : ℝ)+(11/16 : ℝ))/2=(19/32 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound1 (t : ℝ) (htI : (⟨(11/16:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-1601064843387/10000000000000:ℚ), (-352495869337/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(724501050377/2000000000000:ℚ), (5122252490207/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (3622505251885,3622505251888)) (right:=powerIntervalFromScaled (25/32:ℚ) (5122252490204,5122252490207)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(4724501050377/2000000000000:ℚ), (25122252490207/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(2746557214269/2000000000000:ℚ), (7024138967241/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4724501050377/2000000000000:ℚ) (13732786071345,13732786071348)) (right:=powerIntervalFromScaled (25122252490207/10000000000000:ℚ) (14048277934479,14048277934482)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(162651939841/10000000000000:ℚ), (427605771893/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (162651939841,162651939844)) (right:=powerIntervalFromScaled (5/16:ℚ) (427605771890,427605771893)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(162651939841/5000000000000:ℚ), (427605771893/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65757468564303/10000000000000:ℚ), (6628737622841/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(1001831676443/500000000000:ℚ), (20096064089387/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65757468564303/10000000000000:ℚ) (20036633528860,20036633528863)) (right:=powerIntervalFromScaled (6628737622841/1000000000000:ℚ) (20096064089384,20096064089387)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(5269098548197/10000000000000:ℚ), (819560398433/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (5269098548197,5269098548200)) (right:=powerIntervalFromScaled (25/32:ℚ) (6556483187461,6556483187464)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(17201538805857/10000000000000:ℚ), (447069964863/250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2746557214269/2000000000000:ℚ) (17201538805857,17201538805860)) (right:=powerIntervalFromScaled (7024138967241/5000000000000:ℚ) (17882798594517,17882798594520)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1473230971189/5000000000000:ℚ), (762313565253/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/16:ℚ), (-7/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/16 : ℝ)
  have h46 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(1368338470051/10000000000000:ℚ), (684169235027/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (1368338470051,1368338470054)) (right:=powerIntervalFromScaled (5/16:ℚ) (1368338470051,1368338470054)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-684169235027/5000000000000:ℚ), (-1368338470051/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/16 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-684169235027/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (7/32 : ℝ)
  have h58 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(743551724991/10000000000000:ℚ), (371775862497/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (743551724991,743551724994)) (right:=powerIntervalFromScaled (7/32:ℚ) (743551724991,743551724994)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-371775862497/5000000000000:ℚ), (-743551724991/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-7/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-743551724991/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-7/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-684169235027/5000000000000:ℚ), (-743551724991/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-684169235027/2500000000000:ℚ), (-743551724991/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(1312744847473/400000000000:ℚ), (8246313299657/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1001831676443/500000000000:ℚ) (32818621186825,32818621186828)) (right:=powerIntervalFromScaled (20096064089387/10000000000000:ℚ) (32985253198625,32985253198628)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-833879316419/10000000000000:ℚ), (-225419438351/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(1473820263577/5000000000000:ℚ), (953273113349/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-834046092283/10000000000000:ℚ), (-450929044477/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(3398569571631/10000000000000:ℚ), (4647138545679/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-1601064843387/10000000000000:ℚ), (-352495869337/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound1 (t : ℝ) (htI : (⟨(25/32:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(53280416691/5000000000000:ℚ), (53280416697/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1280563122551/2500000000000:ℚ), (5122252490207/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (5122252490204,5122252490207)) (right:=powerIntervalFromScaled (25/32:ℚ) (5122252490204,5122252490207)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6280563122551/2500000000000:ℚ), (25122252490207/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7024138967239/5000000000000:ℚ), (7024138967241/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6280563122551/2500000000000:ℚ) (14048277934478,14048277934481)) (right:=powerIntervalFromScaled (25122252490207/10000000000000:ℚ) (14048277934479,14048277934482)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(162651939841/10000000000000:ℚ), (40662984961/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (162651939841,162651939844)) (right:=powerIntervalFromScaled (7/32:ℚ) (162651939841,162651939844)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(162651939841/5000000000000:ℚ), (40662984961/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65757468564303/10000000000000:ℚ), (8219683570539/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(1001831676443/500000000000:ℚ), (626144797777/312500000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65757468564303/10000000000000:ℚ) (20036633528860,20036633528863)) (right:=powerIntervalFromScaled (8219683570539/1250000000000:ℚ) (20036633528861,20036633528864)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(14053897245651/10000000000000:ℚ), (1756737155707/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(4008128171113/2000000000000:ℚ), (2004064085557/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5986743609919/10000000000000:ℚ), (-5986743609909/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(39/32:ℚ), (39/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1142494583119/625000000000:ℚ), (18279913329909/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(6093304443301/10000000000000:ℚ), (6093304443303/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(53280416691/5000000000000:ℚ), (53280416697/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip1 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (11/16 : ℝ)≤t) (hhi : t≤(25/32 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (11/16 : ℝ) (25/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound1 (25/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (53280416691/5000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (25/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(11/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound1 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(-352495869337/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound2 (t : ℝ) (htI : (⟨(25/32:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-329463929241/2500000000000:ℚ), (-5820983809/625000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1280563122551/2500000000000:ℚ), (6963728388933/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (5122252490204,5122252490207)) (right:=powerIntervalFromScaled (7/8:ℚ) (6963728388930,6963728388933)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6280563122551/2500000000000:ℚ), (26963728388933/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7024138967239/5000000000000:ℚ), (2883961009359/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6280563122551/2500000000000:ℚ) (14048277934478,14048277934481)) (right:=powerIntervalFromScaled (26963728388933/10000000000000:ℚ) (14419805046792,14419805046795)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(35696541023/10000000000000:ℚ), (40662984961/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (35696541023,35696541026)) (right:=powerIntervalFromScaled (7/32:ℚ) (162651939841,162651939844)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(35696541023/5000000000000:ℚ), (40662984961/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65503557766667/10000000000000:ℚ), (8219683570539/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20008049633523/10000000000000:ℚ), (626144797777/312500000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65503557766667/10000000000000:ℚ) (20008049633523,20008049633526)) (right:=powerIntervalFromScaled (8219683570539/1250000000000:ℚ) (20036633528861,20036633528864)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(6556483187461/10000000000000:ℚ), (7958546730209/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (6556483187461,6556483187464)) (right:=powerIntervalFromScaled (7/8:ℚ) (7958546730206,7958546730209)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(4470699648627/2500000000000:ℚ), (18699093574039/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7024138967239/5000000000000:ℚ) (17882798594508,17882798594511)) (right:=powerIntervalFromScaled (2883961009359/2000000000000:ℚ) (18699093574036,18699093574039)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3506310699767/10000000000000:ℚ), (445039219569/1000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-7/32:ℚ), (-1/8:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/32 : ℝ)
  have h46 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(743551724991/10000000000000:ℚ), (371775862497/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (743551724991,743551724994)) (right:=powerIntervalFromScaled (7/32:ℚ) (743551724991,743551724994)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-371775862497/5000000000000:ℚ), (-743551724991/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-7/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-371775862497/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/8 : ℝ)
  have h58 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(57114465639/2000000000000:ℚ), (142786164099/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (285572328195,285572328198)) (right:=powerIntervalFromScaled (1/8:ℚ) (285572328195,285572328198)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-142786164099/5000000000000:ℚ), (-57114465639/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/8 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-57114465639/2000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-7/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/8 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-371775862497/5000000000000:ℚ), (-57114465639/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-371775862497/2500000000000:ℚ), (-57114465639/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(51154065931/15625000000:ℚ), (32818621186839/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20008049633523/10000000000000:ℚ) (32738602195840,32738602195843)) (right:=powerIntervalFromScaled (626144797777/312500000000:ℚ) (32818621186836,32818621186839)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-56779434301/1250000000000:ℚ), (-1392245343/80000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(1753856612023/5000000000000:ℚ), (4452172352569/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-454326321503/10000000000000:ℚ), (-21758184251/1250000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(1840889349027/5000000000000:ℚ), (613312334259/1250000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-329463929241/2500000000000:ℚ), (-5820983809/625000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound2 (t : ℝ) (htI : (⟨(7/8:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(38110442249/10000000000000:ℚ), (1905522113/500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(696372838893/1000000000000:ℚ), (6963728388933/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6963728388930,6963728388933)) (right:=powerIntervalFromScaled (7/8:ℚ) (6963728388930,6963728388933)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(2696372838893/1000000000000:ℚ), (26963728388933/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1802475630849/1250000000000:ℚ), (2883961009359/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2696372838893/1000000000000:ℚ) (14419805046792,14419805046795)) (right:=powerIntervalFromScaled (26963728388933/10000000000000:ℚ) (14419805046792,14419805046795)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(35696541023/10000000000000:ℚ), (17848270513/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (35696541023,35696541026)) (right:=powerIntervalFromScaled (1/8:ℚ) (35696541023,35696541026)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(35696541023/5000000000000:ℚ), (17848270513/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65503557766667/10000000000000:ℚ), (16375889441669/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20008049633523/10000000000000:ℚ), (20008049633527/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65503557766667/10000000000000:ℚ) (20008049633523,20008049633526)) (right:=powerIntervalFromScaled (16375889441669/2500000000000:ℚ) (20008049633524,20008049633527)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1442557296881/1000000000000:ℚ), (7212786484407/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(20012051243449/10000000000000:ℚ), (10006025621727/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1396619568661/2500000000000:ℚ), (-1117295654927/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/8:ℚ), (9/8:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16873766150681/10000000000000:ℚ), (3374753230137/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5624588716893/10000000000000:ℚ), (1124917743379/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(38110442249/10000000000000:ℚ), (1905522113/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip2 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (25/32 : ℝ)≤t) (hhi : t≤(7/8 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (25/32 : ℝ) (7/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound2 (7/8 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (38110442249/10000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (7/8 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(25/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound2 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(-5820983809/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound3 (t : ℝ) (htI : (⟨(7/8:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-191462721203/2500000000000:ℚ), (-84907237327/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(696372838893/1000000000000:ℚ), (200540101643/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6963728388930,6963728388933)) (right:=powerIntervalFromScaled (59/64:ℚ) (8021604065717,8021604065720)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(2696372838893/1000000000000:ℚ), (700540101643/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1802475630849/1250000000000:ℚ), (14626033555109/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2696372838893/1000000000000:ℚ) (14419805046792,14419805046795)) (right:=powerIntervalFromScaled (700540101643/250000000000:ℚ) (14626033555106,14626033555109)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1997519271/2000000000000:ℚ), (17848270513/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (9987596355,9987596358)) (right:=powerIntervalFromScaled (1/8:ℚ) (35696541023,35696541026)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1997519271/1000000000000:ℚ), (17848270513/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65452139877331/10000000000000:ℚ), (16375889441669/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20002252778899/10000000000000:ℚ), (20008049633527/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65452139877331/10000000000000:ℚ) (20002252778899,20002252778902)) (right:=powerIntervalFromScaled (16375889441669/2500000000000:ℚ) (20008049633524,20008049633527)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3979273365103/5000000000000:ℚ), (4350700510221/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (7958546730206,7958546730209)) (right:=powerIntervalFromScaled (59/64:ℚ) (8701401020439,8701401020442)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(18699093574029/10000000000000:ℚ), (9579358600589/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1802475630849/1250000000000:ℚ) (18699093574029,18699093574032)) (right:=powerIntervalFromScaled (14626033555109/10000000000000:ℚ) (19158717201175,19158717201178)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(519251018129/1250000000000:ℚ), (4653381184491/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/8:ℚ), (-5/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/8 : ℝ)
  have h46 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(57114465639/2000000000000:ℚ), (142786164099/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (285572328195,285572328198)) (right:=powerIntervalFromScaled (1/8:ℚ) (285572328195,285572328198)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-142786164099/5000000000000:ℚ), (-57114465639/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/8 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-142786164099/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/64 : ℝ)
  have h58 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(127841233363/10000000000000:ℚ), (63920616683/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (127841233363,127841233366)) (right:=powerIntervalFromScaled (5/64:ℚ) (127841233363,127841233366)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-63920616683/5000000000000:ℚ), (-127841233363/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/64 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-127841233363/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-142786164099/5000000000000:ℚ), (-127841233363/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-142786164099/2500000000000:ℚ), (-127841233363/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(4090298015479/1250000000000:ℚ), (16369301097927/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20002252778899/10000000000000:ℚ) (32722384123832,32722384123835)) (right:=powerIntervalFromScaled (20008049633527/10000000000000:ℚ) (32738602195851,32738602195854)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-87271247449/5000000000000:ℚ), (-19524540571/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(415566974829/1000000000000:ℚ), (931048507393/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-174577403397/10000000000000:ℚ), (-19528445479/2500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2116891765103/5000000000000:ℚ), (2414909970181/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-191462721203/2500000000000:ℚ), (-84907237327/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound3 (t : ℝ) (htI : (⟨(59/64:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(7930796379/5000000000000:ℚ), (15861592769/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(8021604065717/10000000000000:ℚ), (200540101643/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (8021604065717,8021604065720)) (right:=powerIntervalFromScaled (59/64:ℚ) (8021604065717,8021604065720)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(28021604065717/10000000000000:ℚ), (700540101643/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7313016777553/5000000000000:ℚ), (14626033555109/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28021604065717/10000000000000:ℚ) (14626033555106,14626033555109)) (right:=powerIntervalFromScaled (700540101643/250000000000:ℚ) (14626033555106,14626033555109)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1997519271/2000000000000:ℚ), (4993798179/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (9987596355,9987596358)) (right:=powerIntervalFromScaled (5/64:ℚ) (9987596355,9987596358)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1997519271/1000000000000:ℚ), (4993798179/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65452139877331/10000000000000:ℚ), (3272606993867/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20002252778899/10000000000000:ℚ), (20002252778903/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65452139877331/10000000000000:ℚ) (20002252778899,20002252778902)) (right:=powerIntervalFromScaled (3272606993867/500000000000:ℚ) (20002252778900,20002252778903)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(914492748033/625000000000:ℚ), (3657970992133/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(10003126614727/5000000000000:ℚ), (20006253229459/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5374369260931/10000000000000:ℚ), (-2687184630461/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(69/64:ℚ), (69/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16170692561069/10000000000000:ℚ), (16170692561073/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5390230853689/10000000000000:ℚ), (5390230853691/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(7930796379/5000000000000:ℚ), (15861592769/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip3 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (7/8 : ℝ)≤t) (hhi : t≤(59/64 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (7/8 : ℝ) (59/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound3 (59/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (7930796379/5000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (59/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(7/8 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound3 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(-84907237327/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound4 (t : ℝ) (htI : (⟨(59/64:ℚ), (121/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-117613450551/2500000000000:ℚ), (-44650728889/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/128:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/128:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(8021604065717/10000000000000:ℚ), (1717272959431/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (8021604065717,8021604065720)) (right:=powerIntervalFromScaled (121/128:ℚ) (8586364797152,8586364797155)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(28021604065717/10000000000000:ℚ), (5717272959431/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7313016777553/5000000000000:ℚ), (14734124288237/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28021604065717/10000000000000:ℚ) (14626033555106,14626033555109)) (right:=powerIntervalFromScaled (5717272959431/2000000000000:ℚ) (14734124288234,14734124288237)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(3799064531/10000000000000:ℚ), (4993798179/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/128:ℚ) (3799064531,3799064534)) (right:=powerIntervalFromScaled (5/64:ℚ) (9987596355,9987596358)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(3799064531/5000000000000:ℚ), (4993798179/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65439762813683/10000000000000:ℚ), (3272606993867/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000856959251/10000000000000:ℚ), (20002252778903/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65439762813683/10000000000000:ℚ) (20000856959251,20000856959254)) (right:=powerIntervalFromScaled (3272606993867/500000000000:ℚ) (20002252778900,20002252778903)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(8701401020439/10000000000000:ℚ), (2270774161231/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (8701401020439,8701401020442)) (right:=powerIntervalFromScaled (121/128:ℚ) (9083096644921,9083096644924)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(1197419825073/625000000000:ℚ), (9700734240441/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7313016777553/5000000000000:ℚ) (19158717201168,19158717201171)) (right:=powerIntervalFromScaled (14734124288237/10000000000000:ℚ) (19401468480879,19401468480882)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4484918772521/10000000000000:ℚ), (2370486643117/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/64:ℚ), (-7/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/64 : ℝ)
  have h46 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(127841233363/10000000000000:ℚ), (63920616683/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (127841233363,127841233366)) (right:=powerIntervalFromScaled (5/64:ℚ) (127841233363,127841233366)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-63920616683/5000000000000:ℚ), (-127841233363/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/64 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-63920616683/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (7/128 : ℝ)
  have h58 : (⟨(7/128:ℚ), (7/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(17367152147/2500000000000:ℚ), (69468608591/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/128:ℚ) (69468608588,69468608591)) (right:=powerIntervalFromScaled (7/128:ℚ) (69468608588,69468608591)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-69468608591/10000000000000:ℚ), (-17367152147/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-7/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-17367152147/2500000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-7/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-63920616683/5000000000000:ℚ), (-17367152147/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-63920616683/2500000000000:ℚ), (-17367152147/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(32718479486647/10000000000000:ℚ), (16361192061923/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20000856959251/10000000000000:ℚ) (32718479486647,32718479486650)) (right:=powerIntervalFromScaled (20002252778903/10000000000000:ℚ) (32722384123843,32722384123846)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-4884137167/625000000000:ℚ), (-10614845227/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(448671274003/1000000000000:ℚ), (4742869675549/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-78161823911/10000000000000:ℚ), (-2654242049/625000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2264590306407/5000000000000:ℚ), (241051574973/500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-117613450551/2500000000000:ℚ), (-44650728889/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound4 (t : ℝ) (htI : (⟨(121/128:ℚ), (121/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(2053182347/2500000000000:ℚ), (41063647/50000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/128:ℚ), (7/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/128:ℚ), (7/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(268323899911/312500000000:ℚ), (1717272959431/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (121/128:ℚ) (8586364797152,8586364797155)) (right:=powerIntervalFromScaled (121/128:ℚ) (8586364797152,8586364797155)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(893323899911/312500000000:ℚ), (5717272959431/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7367062144117/5000000000000:ℚ), (14734124288237/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (893323899911/312500000000:ℚ) (14734124288234,14734124288237)) (right:=powerIntervalFromScaled (5717272959431/2000000000000:ℚ) (14734124288234,14734124288237)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(3799064531/10000000000000:ℚ), (1899532267/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/128:ℚ) (3799064531,3799064534)) (right:=powerIntervalFromScaled (7/128:ℚ) (3799064531,3799064534)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(3799064531/5000000000000:ℚ), (1899532267/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65439762813683/10000000000000:ℚ), (16359940703423/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000856959251/10000000000000:ℚ), (2500107119907/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65439762813683/10000000000000:ℚ) (20000856959251,20000856959254)) (right:=powerIntervalFromScaled (16359940703423/2500000000000:ℚ) (20000856959253,20000856959256)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(14740017937949/10000000000000:ℚ), (14740017937953/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(10002428565321/5000000000000:ℚ), (2500607141331/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5264839192699/10000000000000:ℚ), (-5264839192689/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(135/128:ℚ), (135/128:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(15819155766263/10000000000000:ℚ), (15819155766267/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5273051922087/10000000000000:ℚ), (5273051922089/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(2053182347/2500000000000:ℚ), (41063647/50000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip4 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (59/64 : ℝ)≤t) (hhi : t≤(121/128 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (59/64 : ℝ) (121/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound4 (121/128 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (2053182347/2500000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (121/128 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(59/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound4 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(-44650728889/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound5 (t : ℝ) (htI : (⟨(121/128:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-179851802523/5000000000000:ℚ), (-73322570647/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (7/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (7/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(268323899911/312500000000:ℚ), (9175584710379/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (121/128:ℚ) (8586364797152,8586364797155)) (right:=powerIntervalFromScaled (31/32:ℚ) (9175584710376,9175584710379)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(893323899911/312500000000:ℚ), (29175584710379/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7367062144117/5000000000000:ℚ), (14845469488569/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (893323899911/312500000000:ℚ) (14734124288234,14734124288237)) (right:=powerIntervalFromScaled (29175584710379/10000000000000:ℚ) (14845469488566,14845469488569)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(208441201/2500000000000:ℚ), (1899532267/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (833764804,833764807)) (right:=powerIntervalFromScaled (7/128:ℚ) (3799064531,3799064534)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(208441201/1250000000000:ℚ), (1899532267/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65433832214229/10000000000000:ℚ), (16359940703423/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(250002350983/125000000000:ℚ), (2500107119907/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65433832214229/10000000000000:ℚ) (20000188078640,20000188078643)) (right:=powerIntervalFromScaled (16359940703423/2500000000000:ℚ) (20000856959253,20000856959256)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(9083096644921/10000000000000:ℚ), (9471571313939/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (121/128:ℚ) (9083096644921,9083096644924)) (right:=powerIntervalFromScaled (31/32:ℚ) (9471571313936,9471571313939)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(2425183560109/1250000000000:ℚ), (614151693149/312500000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7367062144117/5000000000000:ℚ) (19401468480872,19401468480875)) (right:=powerIntervalFromScaled (14845469488569/10000000000000:ℚ) (19652854180765,19652854180768)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4621769724323/10000000000000:ℚ), (976376744191/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-7/128:ℚ), (-1/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/128 : ℝ)
  have h46 : (⟨(7/128:ℚ), (7/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(17367152147/2500000000000:ℚ), (69468608591/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/128:ℚ) (69468608588,69468608591)) (right:=powerIntervalFromScaled (7/128:ℚ) (69468608588,69468608591)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-69468608591/10000000000000:ℚ), (-17367152147/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-7/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-69468608591/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/32 : ℝ)
  have h58 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(26680473763/10000000000000:ℚ), (13340236883/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (26680473763,26680473766)) (right:=powerIntervalFromScaled (1/32:ℚ) (26680473763,26680473766)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-13340236883/5000000000000:ℚ), (-26680473763/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-26680473763/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-7/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-69468608591/10000000000000:ℚ), (-26680473763/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-69468608591/5000000000000:ℚ), (-26680473763/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(32716608442347/10000000000000:ℚ), (4089809935833/1250000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (250002350983/125000000000:ℚ) (32716608442347,32716608442350)) (right:=powerIntervalFromScaled (2500107119907/1250000000000:ℚ) (32718479486661,32718479486664)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-42466876549/10000000000000:ℚ), (-16309115937/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(1155904608053/2500000000000:ℚ), (1220959118611/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-1699014797/400000000000:ℚ), (-101952361/62500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(1159982702493/2500000000000:ℚ), (4926311844369/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-179851802523/5000000000000:ℚ), (-73322570647/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound5 (t : ℝ) (htI : (⟨(31/32:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1546275293/5000000000000:ℚ), (3092550597/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1146948088797/1250000000000:ℚ), (9175584710379/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9175584710376,9175584710379)) (right:=powerIntervalFromScaled (31/32:ℚ) (9175584710376,9175584710379)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(3646948088797/1250000000000:ℚ), (29175584710379/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7422734744283/5000000000000:ℚ), (14845469488569/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3646948088797/1250000000000:ℚ) (14845469488566,14845469488569)) (right:=powerIntervalFromScaled (29175584710379/10000000000000:ℚ) (14845469488566,14845469488569)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(208441201/2500000000000:ℚ), (833764807/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (833764804,833764807)) (right:=powerIntervalFromScaled (1/32:ℚ) (833764804,833764807)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(208441201/1250000000000:ℚ), (833764807/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65433832214229/10000000000000:ℚ), (32716916107119/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(250002350983/125000000000:ℚ), (5000047019661/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65433832214229/10000000000000:ℚ) (20000188078640,20000188078643)) (right:=powerIntervalFromScaled (32716916107119/5000000000000:ℚ) (20000188078641,20000188078644)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(14851407676361/10000000000000:ℚ), (2970281535273/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(4000837623251/2000000000000:ℚ), (1000209405813/500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5152780439899/10000000000000:ℚ), (-515278043989/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(33/32:ℚ), (33/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(15467618971457/10000000000000:ℚ), (15467618971461/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1031174598097/2000000000000:ℚ), (5155872990487/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1546275293/5000000000000:ℚ), (3092550597/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip5 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (121/128 : ℝ)≤t) (hhi : t≤(31/32 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (121/128 : ℝ) (31/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound5 (31/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1546275293/5000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (31/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(121/128 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound5 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(-73322570647/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound6 (t : ℝ) (htI : (⟨(31/32:ℚ), (251/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-3162336929/156250000000:ℚ), (-12359004589/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/256:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/256:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1146948088797/1250000000000:ℚ), (2369875263629/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9175584710376,9175584710379)) (right:=powerIntervalFromScaled (251/256:ℚ) (9479501054513,9479501054516)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(3646948088797/1250000000000:ℚ), (7369875263629/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7422734744283/5000000000000:ℚ), (745117330029/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3646948088797/1250000000000:ℚ) (14845469488566,14845469488569)) (right:=powerIntervalFromScaled (7369875263629/2500000000000:ℚ) (14902346600577,14902346600580)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(233280481/10000000000000:ℚ), (833764807/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/256:ℚ) (233280481,233280484)) (right:=powerIntervalFromScaled (1/32:ℚ) (833764804,833764807)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(233280481/5000000000000:ℚ), (833764807/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432631245583/10000000000000:ℚ), (32716916107119/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000013155787/2500000000000:ℚ), (5000047019661/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432631245583/10000000000000:ℚ) (20000052623148,20000052623151)) (right:=powerIntervalFromScaled (32716916107119/5000000000000:ℚ) (20000188078641,20000188078644)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(591973207121/625000000000:ℚ), (9668335736877/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9471571313936,9471571313939)) (right:=powerIntervalFromScaled (251/256:ℚ) (9668335736874,9668335736877)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(9826427090379/5000000000000:ℚ), (3956356920779/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7422734744283/5000000000000:ℚ) (19652854180758,19652854180761)) (right:=powerIntervalFromScaled (745117330029/500000000000:ℚ) (19781784603892,19781784603895)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1197006678567/2500000000000:ℚ), (1229889517313/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/32:ℚ), (-5/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/32 : ℝ)
  have h46 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(26680473763/10000000000000:ℚ), (13340236883/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (26680473763,26680473766)) (right:=powerIntervalFromScaled (1/32:ℚ) (26680473763,26680473766)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-13340236883/5000000000000:ℚ), (-26680473763/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-13340236883/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/256 : ℝ)
  have h58 : (⟨(5/256:ℚ), (5/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(5971980363/5000000000000:ℚ), (11943960729/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/256:ℚ) (11943960726,11943960729)) (right:=powerIntervalFromScaled (5/256:ℚ) (11943960726,11943960729)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-11943960729/10000000000000:ℚ), (-5971980363/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-5971980363/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-13340236883/5000000000000:ℚ), (-5971980363/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-13340236883/2500000000000:ℚ), (-5971980363/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(6543245908247/2000000000000:ℚ), (16358304221181/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5000013155787/2500000000000:ℚ) (32716229541235,32716229541238)) (right:=powerIntervalFromScaled (5000047019661/2500000000000:ℚ) (32716608442359,32716608442362)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-16310237543/10000000000000:ℚ), (-1825366579/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4789941924953/10000000000000:ℚ), (7689884207/15625000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-16313499591/10000000000000:ℚ), (-7302926609/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2398622425781/5000000000000:ℚ), (4937839392071/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-3162336929/156250000000:ℚ), (-12359004589/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound6 (t : ℝ) (htI : (⟨(251/256:ℚ), (251/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1538430223/10000000000000:ℚ), (307686047/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/256:ℚ), (5/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/256:ℚ), (5/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9479501054513/10000000000000:ℚ), (2369875263629/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (251/256:ℚ) (9479501054513,9479501054516)) (right:=powerIntervalFromScaled (251/256:ℚ) (9479501054513,9479501054516)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(29479501054513/10000000000000:ℚ), (7369875263629/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(116424582817/78125000000:ℚ), (745117330029/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29479501054513/10000000000000:ℚ) (14902346600576,14902346600579)) (right:=powerIntervalFromScaled (7369875263629/2500000000000:ℚ) (14902346600577,14902346600580)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(233280481/10000000000000:ℚ), (58320121/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/256:ℚ) (233280481,233280484)) (right:=powerIntervalFromScaled (5/256:ℚ) (233280481,233280484)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(233280481/5000000000000:ℚ), (58320121/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432631245583/10000000000000:ℚ), (8179078905699/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000013155787/2500000000000:ℚ), (1250003288947/625000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432631245583/10000000000000:ℚ) (20000052623148,20000052623151)) (right:=powerIntervalFromScaled (8179078905699/1250000000000:ℚ) (20000052623149,20000052623152)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(931769221201/625000000000:ℚ), (14908307539221/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(2500506579209/1250000000000:ℚ), (20004052633677/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5095745094461/10000000000000:ℚ), (-5095745094451/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(261/256:ℚ), (261/256:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(7645925287027/5000000000000:ℚ), (7645925287029/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1274320881171/2500000000000:ℚ), (2548641762343/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1538430223/10000000000000:ℚ), (307686047/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip6 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (31/32 : ℝ)≤t) (hhi : t≤(251/256 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (31/32 : ℝ) (251/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound6 (251/256 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1538430223/10000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (251/256 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(31/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound6 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(-12359004589/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound7 (t : ℝ) (htI : (⟨(251/256:ℚ), (127/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-140848684001/10000000000000:ℚ), (-63172199/250000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/128:ℚ), (5/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/128:ℚ), (5/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9479501054513/10000000000000:ℚ), (9789692848781/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (251/256:ℚ) (9479501054513,9479501054516)) (right:=powerIntervalFromScaled (127/128:ℚ) (9789692848778,9789692848781)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(29479501054513/10000000000000:ℚ), (29789692848781/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(116424582817/78125000000:ℚ), (14960017883249/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29479501054513/10000000000000:ℚ) (14902346600576,14902346600579)) (right:=powerIntervalFromScaled (29789692848781/10000000000000:ℚ) (14960017883246,14960017883249)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(19474259/10000000000000:ℚ), (58320121/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/128:ℚ) (19474259,19474262)) (right:=powerIntervalFromScaled (5/256:ℚ) (233280481,233280484)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(19474259/5000000000000:ℚ), (58320121/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432203633139/10000000000000:ℚ), (8179078905699/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000004392989/10000000000000:ℚ), (1250003288947/625000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432203633139/10000000000000:ℚ) (20000004392989,20000004392992)) (right:=powerIntervalFromScaled (8179078905699/1250000000000:ℚ) (20000052623149,20000052623152)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(4834167868437/5000000000000:ℚ), (246669426111/250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (251/256:ℚ) (9668335736874,9668335736877)) (right:=powerIntervalFromScaled (127/128:ℚ) (9866777044437,9866777044440)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19781784603883/10000000000000:ℚ), (9956436242683/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (116424582817/78125000000:ℚ) (19781784603883,19781784603886)) (right:=powerIntervalFromScaled (14960017883249/10000000000000:ℚ) (19912872485363,19912872485366)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4855319464321/10000000000000:ℚ), (997561872401/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/256:ℚ), (-1/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/256 : ℝ)
  have h46 : (⟨(5/256:ℚ), (5/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(5971980363/5000000000000:ℚ), (11943960729/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/256:ℚ) (11943960726,11943960729)) (right:=powerIntervalFromScaled (5/256:ℚ) (11943960726,11943960729)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-11943960729/10000000000000:ℚ), (-5971980363/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-11943960729/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/128 : ℝ)
  have h58 : (⟨(1/128:ℚ), (1/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(311588173/1250000000000:ℚ), (2492705387/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/128:ℚ) (2492705384,2492705387)) (right:=powerIntervalFromScaled (1/128:ℚ) (2492705384,2492705387)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-2492705387/10000000000000:ℚ), (-311588173/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-311588173/1250000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-11943960729/10000000000000:ℚ), (-311588173/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-11943960729/5000000000000:ℚ), (-311588173/625000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(3271609463049/1000000000000:ℚ), (32716229541249/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20000004392989/10000000000000:ℚ) (32716094630490,32716094630493)) (right:=powerIntervalFromScaled (1250003288947/625000000000:ℚ) (32716229541246,32716229541249)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-7301580989/10000000000000:ℚ), (-304766829/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(2428630796053/5000000000000:ℚ), (19959217943/40000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-3651520653/5000000000000:ℚ), (-1524138911/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4858785731017/10000000000000:ℚ), (312319220441/625000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-140848684001/10000000000000:ℚ), (-63172199/250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound7 (t : ℝ) (htI : (⟨(127/128:ℚ), (127/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(691555409/10000000000000:ℚ), (691555421/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/128:ℚ), (1/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/128:ℚ), (1/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(4894846424389/5000000000000:ℚ), (9789692848781/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127/128:ℚ) (9789692848778,9789692848781)) (right:=powerIntervalFromScaled (127/128:ℚ) (9789692848778,9789692848781)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(14894846424389/5000000000000:ℚ), (29789692848781/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(2992003576649/2000000000000:ℚ), (14960017883249/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14894846424389/5000000000000:ℚ) (14960017883245,14960017883248)) (right:=powerIntervalFromScaled (29789692848781/10000000000000:ℚ) (14960017883246,14960017883249)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(19474259/10000000000000:ℚ), (9737131/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/128:ℚ) (19474259,19474262)) (right:=powerIntervalFromScaled (1/128:ℚ) (19474259,19474262)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(19474259/5000000000000:ℚ), (9737131/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432203633139/10000000000000:ℚ), (16358050908287/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000004392989/10000000000000:ℚ), (20000004392993/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432203633139/10000000000000:ℚ) (20000004392989,20000004392992)) (right:=powerIntervalFromScaled (16358050908287/2500000000000:ℚ) (20000004392990,20000004392993)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(7483000945199/5000000000000:ℚ), (14966001890403/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(20004004393867/10000000000000:ℚ), (1250250274617/625000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2519001251737/5000000000000:ℚ), (-629750312933/1250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(129/128:ℚ), (129/128:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(15116082176651/10000000000000:ℚ), (3023216435331/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5038694058883/10000000000000:ℚ), (1007738811777/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(691555409/10000000000000:ℚ), (691555421/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip7 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (251/256 : ℝ)≤t) (hhi : t≤(127/128 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (251/256 : ℝ) (127/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound7 (127/128 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (691555409/10000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (127/128 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(251/256 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound7 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(-63172199/250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound8 (t : ℝ) (htI : (⟨(127/128:ℚ), (257/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-19023088687/2500000000000:ℚ), (14845042887/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/256:ℚ), (1/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(0:ℚ), (1/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(4894846424389/5000000000000:ℚ), (5053106627767/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127/128:ℚ) (9789692848778,9789692848781)) (right:=powerIntervalFromScaled (257/256:ℚ) (10106213255531,10106213255534)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(14894846424389/5000000000000:ℚ), (15053106627767/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(2992003576649/2000000000000:ℚ), (15018476508063/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14894846424389/5000000000000:ℚ) (14960017883245,14960017883248)) (right:=powerIntervalFromScaled (15053106627767/5000000000000:ℚ) (15018476508060,15018476508063)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(0:ℚ), (9737131/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1/128:ℚ) (19474259,19474262)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(0:ℚ), (9737131/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432164684621/10000000000000:ℚ), (16358050908287/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(9999999999999/5000000000000:ℚ), (20000004392993/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432164684621/10000000000000:ℚ) (19999999999998,20000000000001)) (right:=powerIntervalFromScaled (16358050908287/2500000000000:ℚ) (20000004392990,20000004392993)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(9866777044437/10000000000000:ℚ), (2516722367137/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127/128:ℚ) (9866777044437,9866777044440)) (right:=powerIntervalFromScaled (257/256:ℚ) (10066889468545,10066889468548)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(9956436242677/5000000000000:ℚ), (250576458599/125000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2992003576649/2000000000000:ℚ) (19912872485354,19912872485357)) (right:=powerIntervalFromScaled (15018476508063/10000000000000:ℚ) (20046116687917,20046116687920)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(615254889391/1250000000000:ℚ), (5055468253489/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/128:ℚ), (1/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/128 : ℝ)
  have h46 : (⟨(1/128:ℚ), (1/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(311588173/1250000000000:ℚ), (2492705387/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/128:ℚ) (2492705384,2492705387)) (right:=powerIntervalFromScaled (1/128:ℚ) (2492705384,2492705387)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-2492705387/10000000000000:ℚ), (-311588173/1250000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-2492705387/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/256 : ℝ)
  have h58 : (⟨(1/256:ℚ), (1/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(1523841/20000000000:ℚ), (761920503/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/256:ℚ) (761920500,761920503)) (right:=powerIntervalFromScaled (1/256:ℚ) (761920500,761920503)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h60SignedHi : signedNormPower p (1/256 : ℝ)=v60 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v60,v36,v58,v2,v50]
  have h60Hi : v60≤(761920503/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h60.2
  have h44Lo : (-1/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v68 : ℝ := signedNormPower p v44
  have h68 : (⟨(-2492705387/10000000000000:ℚ), (761920503/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h60SignedHi.trans_le h60Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v70 : ℝ := v4 * v68
  have h70 : (⟨(-2492705387/5000000000000:ℚ), (761920503/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v28 ^ v36
  have h72 : (⟨(1022377573197/312500000000:ℚ), (4089511828813/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9999999999999/5000000000000:ℚ) (32716082342304,32716082342307)) (right:=powerIntervalFromScaled (20000004392993/10000000000000:ℚ) (32716094630501,32716094630504)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-380960251/2500000000000:ℚ), (116444337/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v34 * v42
  have h76 : (⟨(2462003965387/5000000000000:ℚ), (5057490440791/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v0 * v74
  have h78 : (⟨(-1524145773/10000000000000:ℚ), (58233813/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h74) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(492354206027/1000000000000:ℚ), (1264753646641/2500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v30 / v6
  have h82 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v80 - v82
  have h84 : (⟨(-19023088687/2500000000000:ℚ), (14845042887/2500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h80 h82) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v68,v70,v72,v74,v76,v78,v80,v82,v84,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h84

private theorem cyclicDeficitBound8 (t : ℝ) (htI : (⟨(511/512:ℚ), (511/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(54409361/1000000000000:ℚ), (272046811/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/512:ℚ), (1/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/512:ℚ), (1/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9947158660079/10000000000000:ℚ), (4973579330041/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (511/512:ℚ) (9947158660079,9947158660082)) (right:=powerIntervalFromScaled (511/512:ℚ) (9947158660079,9947158660082)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(29947158660079/10000000000000:ℚ), (14973579330041/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14989149210573/10000000000000:ℚ), (14989149210577/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29947158660079/10000000000000:ℚ) (14989149210573,14989149210576)) (right:=powerIntervalFromScaled (14973579330041/5000000000000:ℚ) (14989149210574,14989149210577)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(454859/10000000000000:ℚ), (227431/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/512:ℚ) (454859,454862)) (right:=powerIntervalFromScaled (1/512:ℚ) (454859,454862)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(454859/5000000000000:ℚ), (227431/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432165594339/10000000000000:ℚ), (16358041398587/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4000000020521/2000000000000:ℚ), (20000000102609/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432165594339/10000000000000:ℚ) (20000000102605,20000000102608)) (right:=powerIntervalFromScaled (16358041398587/2500000000000:ℚ) (20000000102606,20000000102609)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(14995144870257/10000000000000:ℚ), (7497572435131/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(160032000821/80000000000:ℚ), (2000400010263/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5008855232373/10000000000000:ℚ), (-5008855232363/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(513/512:ℚ), (513/512:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(300563959559/200000000000:ℚ), (7514098988977/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5009399325983/10000000000000:ℚ), (1001879865197/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(54409361/1000000000000:ℚ), (272046811/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip8 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (127/128 : ℝ)≤t) (hhi : t≤(257/256 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (127/128 : ℝ) (257/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound8 (511/512 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (54409361/1000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (511/512 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(127/128 : ℝ)) hi
    (L:=(19023088687/2500000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound8 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-19023088687/2500000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(14845042887/2500000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((127/128 : ℝ)+(257/256 : ℝ))/2=(511/512 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound9 (t : ℝ) (htI : (⟨(257/256:ℚ), (65/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-7226207173/5000000000000:ℚ), (62235350613/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/64:ℚ), (-1/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/256:ℚ), (1/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(10106213255531/10000000000000:ℚ), (10429115255349/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (257/256:ℚ) (10106213255531,10106213255534)) (right:=powerIntervalFromScaled (65/64:ℚ) (10429115255346,10429115255349)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(30106213255531/10000000000000:ℚ), (30429115255349/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(750923825403/500000000000:ℚ), (1507771549833/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30106213255531/10000000000000:ℚ) (15018476508060,15018476508063)) (right:=powerIntervalFromScaled (30429115255349/10000000000000:ℚ) (15077715498327,15077715498330)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2381/8000000000:ℚ), (63712153/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/256:ℚ) (2976250,2976253)) (right:=powerIntervalFromScaled (1/64:ℚ) (127424303,127424306)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2381/4000000000:ℚ), (63712153/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432170637121/10000000000000:ℚ), (16358104883309/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000000671379/10000000000000:ℚ), (20000028744263/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432170637121/10000000000000:ℚ) (20000000671379,20000000671382)) (right:=powerIntervalFromScaled (16358104883309/2500000000000:ℚ) (20000028744260,20000028744263)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(2013377893709/2000000000000:ℚ), (1283583416043/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (257/256:ℚ) (10066889468545,10066889468548)) (right:=powerIntervalFromScaled (65/64:ℚ) (10268667328341,10268667328344)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(2004611668791/1000000000000:ℚ), (1009075786671/500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (750923825403/500000000000:ℚ) (20046116687910,20046116687913)) (right:=powerIntervalFromScaled (1507771549833/1000000000000:ℚ) (20181515733417,20181515733420)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(997634627797/2000000000000:ℚ), (5122521976807/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/256:ℚ), (1/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/256 : ℝ)
  have h46 : (⟨(1/256:ℚ), (1/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(1523841/20000000000:ℚ), (761920503/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/256:ℚ) (761920500,761920503)) (right:=powerIntervalFromScaled (1/256:ℚ) (761920500,761920503)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/256 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (1523841/20000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (1/64 : ℝ)
  have h56 : (⟨(1/64:ℚ), (1/64:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/64:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(4077577731/5000000000000:ℚ), (1631031093/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/64:ℚ) (8155155462,8155155465)) (right:=powerIntervalFromScaled (1/64:ℚ) (8155155462,8155155465)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (1/64 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(1631031093/2000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(1523841/20000000000:ℚ), (1631031093/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(1523841/10000000000:ℚ), (1631031093/1000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(8179021055077/2500000000000:ℚ), (16358081373263/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20000000671379/10000000000000:ℚ) (32716084220308,32716084220311)) (right:=powerIntervalFromScaled (20000028744263/10000000000000:ℚ) (32716162746523,32716162746526)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(465776201/10000000000000:ℚ), (997082097/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(62377105103/125000000000:ℚ), (2562285492799/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(116467339/2500000000000:ℚ), (311650473/625000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(155786937521/312500000000:ℚ), (2562052558121/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(-7226207173/5000000000000:ℚ), (62235350613/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound9 (t : ℝ) (htI : (⟨(517/512:ℚ), (517/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(163982957/2000000000000:ℚ), (204978699/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-5/512:ℚ), (-5/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/512:ℚ), (5/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5133431626023/5000000000000:ℚ), (10266863252049/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (517/512:ℚ) (10266863252046,10266863252049)) (right:=powerIntervalFromScaled (517/512:ℚ) (10266863252046,10266863252049)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(15133431626023/5000000000000:ℚ), (30266863252049/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3761999724767/2500000000000:ℚ), (15047998899071/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15133431626023/5000000000000:ℚ) (15047998899068,15047998899071)) (right:=powerIntervalFromScaled (30266863252049/10000000000000:ℚ) (15047998899068,15047998899071)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(35652263/10000000000000:ℚ), (17826133/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/512:ℚ) (35652263,35652266)) (right:=powerIntervalFromScaled (5/512:ℚ) (35652263,35652266)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(35652263/5000000000000:ℚ), (17826133/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432235989147/10000000000000:ℚ), (16358058997289/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000008042411/10000000000000:ℚ), (4000001608483/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432235989147/10000000000000:ℚ) (20000008042411,20000008042414)) (right:=powerIntervalFromScaled (16358058997289/2500000000000:ℚ) (20000008042412,20000008042415)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(15054018098627/10000000000000:ℚ), (15054018098631/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(20004008044019/10000000000000:ℚ), (2500501005503/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-4949989945397/10000000000000:ℚ), (-1237497486347/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(507/512:ℚ), (507/512:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(14852429580547/10000000000000:ℚ), (14852429580551/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2475404930091/5000000000000:ℚ), (618851232523/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(163982957/2000000000000:ℚ), (204978699/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip9 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (257/256 : ℝ)≤t) (hhi : t≤(65/64 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (257/256 : ℝ) (65/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound9 (517/512 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (163982957/2000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (517/512 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(257/256 : ℝ)) hi
    (L:=(62235350613/5000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound9 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-7226207173/5000000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(62235350613/5000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((257/256 : ℝ)+(65/64 : ℝ))/2=(517/512 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound10 (t : ℝ) (htI : (⟨(65/64:ℚ), (263/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(43113723643/10000000000000:ℚ), (186413448779/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/256:ℚ), (-1/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/64:ℚ), (7/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5214557627673/5000000000000:ℚ), (10758451649741/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65/64:ℚ) (10429115255346,10429115255349)) (right:=powerIntervalFromScaled (263/256:ℚ) (10758451649738,10758451649741)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(15214557627673/5000000000000:ℚ), (30758451649741/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(15077715498327/10000000000000:ℚ), (756886386961/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15214557627673/5000000000000:ℚ) (15077715498327,15077715498330)) (right:=powerIntervalFromScaled (30758451649741/10000000000000:ℚ) (15137727739217,15137727739220)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(127424303/10000000000000:ℚ), (290305583/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/64:ℚ) (127424303,127424306)) (right:=powerIntervalFromScaled (7/256:ℚ) (580611163,580611166)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(127424303/5000000000000:ℚ), (290305583/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432419533227/10000000000000:ℚ), (16358331476739/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000028744259/10000000000000:ℚ), (20000130973179/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432419533227/10000000000000:ℚ) (20000028744259,20000028744262)) (right:=powerIntervalFromScaled (16358331476739/2500000000000:ℚ) (20000130973176,20000130973179)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(10268667328341/10000000000000:ℚ), (2094421005577/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65/64:ℚ) (10268667328341,10268667328344)) (right:=powerIntervalFromScaled (263/256:ℚ) (10472105027882,10472105027885)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(2018151573341/1000000000000:ℚ), (2539883476869/1250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15077715498327/10000000000000:ℚ) (20181515733410,20181515733413)) (right:=powerIntervalFromScaled (756886386961/500000000000:ℚ) (20319067814949,20319067814952)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(505370985611/1000000000000:ℚ), (2594479316177/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/64:ℚ), (7/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/64 : ℝ)
  have h46 : (⟨(1/64:ℚ), (1/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(4077577731/5000000000000:ℚ), (1631031093/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/64:ℚ) (8155155462,8155155465)) (right:=powerIntervalFromScaled (1/64:ℚ) (8155155462,8155155465)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/64 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (4077577731/5000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (7/256 : ℝ)
  have h56 : (⟨(7/256:ℚ), (7/256:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/256:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(21233779723/10000000000000:ℚ), (10616889863/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/256:ℚ) (21233779723,21233779726)) (right:=powerIntervalFromScaled (7/256:ℚ) (21233779723,21233779726)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (7/256 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(10616889863/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(7/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(4077577731/5000000000000:ℚ), (10616889863/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(4077577731/2500000000000:ℚ), (10616889863/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(2044760171657/625000000000:ℚ), (1635822435231/500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20000028744259/10000000000000:ℚ) (32716162746512,32716162746515)) (right:=powerIntervalFromScaled (20000130973179/10000000000000:ℚ) (32716448704617,32716448704620)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(2492677471/5000000000000:ℚ), (12980605269/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(1263932835013/2500000000000:ℚ), (5191034215807/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(1246588003/2500000000000:ℚ), (12983201391/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(5042748138661/10000000000000:ℚ), (1037209572759/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(43113723643/10000000000000:ℚ), (186413448779/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound10 (t : ℝ) (htI : (⟨(65/64:ℚ), (65/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(308240449/2500000000000:ℚ), (1232961807/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/64:ℚ), (-1/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/64:ℚ), (1/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5214557627673/5000000000000:ℚ), (10429115255349/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65/64:ℚ) (10429115255346,10429115255349)) (right:=powerIntervalFromScaled (65/64:ℚ) (10429115255346,10429115255349)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(15214557627673/5000000000000:ℚ), (30429115255349/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(15077715498327/10000000000000:ℚ), (1507771549833/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15214557627673/5000000000000:ℚ) (15077715498327,15077715498330)) (right:=powerIntervalFromScaled (30429115255349/10000000000000:ℚ) (15077715498327,15077715498330)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(127424303/10000000000000:ℚ), (63712153/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/64:ℚ) (127424303,127424306)) (right:=powerIntervalFromScaled (1/64:ℚ) (127424303,127424306)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(127424303/5000000000000:ℚ), (63712153/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65432419533227/10000000000000:ℚ), (16358104883309/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000028744259/10000000000000:ℚ), (20000028744263/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432419533227/10000000000000:ℚ) (20000028744259,20000028744262)) (right:=powerIntervalFromScaled (16358104883309/2500000000000:ℚ) (20000028744260,20000028744263)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(7541873292263/5000000000000:ℚ), (1508374658453/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(20004028750007/10000000000000:ℚ), (5001007187503/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2460141082743/5000000000000:ℚ), (-4920282165477/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(63/64:ℚ), (63/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(7382272690923/5000000000000:ℚ), (295290907637/200000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2460757563641/5000000000000:ℚ), (1230378781821/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(308240449/2500000000000:ℚ), (1232961807/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip10 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (65/64 : ℝ)≤t) (hhi : t≤(263/256 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (65/64 : ℝ) (263/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound10 (65/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (308240449/2500000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (65/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(65/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound10 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (43113723643/10000000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound11 (t : ℝ) (htI : (⟨(263/256:ℚ), (133/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(242897571/25000000000:ℚ), (244251813729/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-5/128:ℚ), (-7/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/256:ℚ), (5/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5379225824869/5000000000000:ℚ), (11094275063829/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (263/256:ℚ) (10758451649738,10758451649741)) (right:=powerIntervalFromScaled (133/128:ℚ) (11094275063826,11094275063829)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(15379225824869/5000000000000:ℚ), (31094275063829/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(15137727739217/10000000000000:ℚ), (15198505987643/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15379225824869/5000000000000:ℚ) (15137727739217,15137727739220)) (right:=powerIntervalFromScaled (31094275063829/10000000000000:ℚ) (15198505987640,15198505987643)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(580611163/10000000000000:ℚ), (1526404699/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/256:ℚ) (580611163,580611166)) (right:=powerIntervalFromScaled (5/128:ℚ) (1526404696,1526404699)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(580611163/5000000000000:ℚ), (1526404699/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65433325906947/10000000000000:ℚ), (32717608747011/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(800005238927/400000000000:ℚ), (2000034432037/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65433325906947/10000000000000:ℚ) (20000130973175,20000130973178)) (right:=powerIntervalFromScaled (32717608747011/5000000000000:ℚ) (20000344320367,20000344320370)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(5236052513941/5000000000000:ℚ), (10677197053911/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (263/256:ℚ) (10472105027882,10472105027885)) (right:=powerIntervalFromScaled (133/128:ℚ) (10677197053908,10677197053911)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(10159533907471/5000000000000:ℚ), (20458770808867/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15137727739217/10000000000000:ℚ) (20319067814942,20319067814945)) (right:=powerIntervalFromScaled (15198505987643/10000000000000:ℚ) (20458770808864,20458770808867)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(5118638419539/10000000000000:ℚ), (5254767172961/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(7/256:ℚ), (5/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/256 : ℝ)
  have h46 : (⟨(7/256:ℚ), (7/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(21233779723/10000000000000:ℚ), (10616889863/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/256:ℚ) (21233779723,21233779726)) (right:=powerIntervalFromScaled (7/256:ℚ) (21233779723,21233779726)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (7/256 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (21233779723/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (5/128 : ℝ)
  have h56 : (⟨(5/128:ℚ), (5/128:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/128:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(4884495033/1250000000000:ℚ), (39075960267/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/128:ℚ) (39075960264,39075960267)) (right:=powerIntervalFromScaled (5/128:ℚ) (39075960264,39075960267)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (5/128 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(39075960267/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (7/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(5/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(21233779723/10000000000000:ℚ), (39075960267/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(21233779723/5000000000000:ℚ), (39075960267/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(16358224352303/5000000000000:ℚ), (204481534311/62500000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (800005238927/400000000000:ℚ) (32716448704606,32716448704609)) (right:=powerIntervalFromScaled (2000034432037/1000000000000:ℚ) (32717045489757,32717045489760)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(2596051007/2000000000000:ℚ), (23887653957/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(2560342937453/5000000000000:ℚ), (5256869079831/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(6491425543/5000000000000:ℚ), (186659621/78125000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(2548396721709/5000000000000:ℚ), (1048777245749/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(242897571/25000000000:ℚ), (244251813729/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound11 (t : ℝ) (htI : (⟨(263/256:ℚ), (263/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(2577492419/10000000000000:ℚ), (257749243/1000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/256:ℚ), (-7/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/256:ℚ), (7/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5379225824869/5000000000000:ℚ), (10758451649741/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (263/256:ℚ) (10758451649738,10758451649741)) (right:=powerIntervalFromScaled (263/256:ℚ) (10758451649738,10758451649741)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(15379225824869/5000000000000:ℚ), (30758451649741/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(15137727739217/10000000000000:ℚ), (756886386961/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15379225824869/5000000000000:ℚ) (15137727739217,15137727739220)) (right:=powerIntervalFromScaled (30758451649741/10000000000000:ℚ) (15137727739217,15137727739220)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(580611163/10000000000000:ℚ), (290305583/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/256:ℚ) (580611163,580611166)) (right:=powerIntervalFromScaled (7/256:ℚ) (580611163,580611166)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(580611163/5000000000000:ℚ), (290305583/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65433325906947/10000000000000:ℚ), (16358331476739/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(800005238927/400000000000:ℚ), (20000130973179/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65433325906947/10000000000000:ℚ) (20000130973175,20000130973178)) (right:=powerIntervalFromScaled (16358331476739/2500000000000:ℚ) (20000130973176,20000130973179)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1892972853789/1250000000000:ℚ), (3785945707579/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(20004130999369/10000000000000:ℚ), (10002065499687/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2430174084531/5000000000000:ℚ), (-4860348169053/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(249/256:ℚ), (249/256:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(14588776984443/10000000000000:ℚ), (14588776984447/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(4862925661481/10000000000000:ℚ), (4862925661483/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(2577492419/10000000000000:ℚ), (257749243/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip11 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (263/256 : ℝ)≤t) (hhi : t≤(133/128 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (263/256 : ℝ) (133/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound11 (263/256 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (2577492419/10000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (263/256 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(263/256 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound11 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (242897571/25000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound12 (t : ℝ) (htI : (⟨(133/128:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(4801303443/500000000000:ℚ), (200218655467/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (-5/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/128:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5547137531913/5000000000000:ℚ), (1178559258507/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (133/128:ℚ) (11094275063826,11094275063829)) (right:=powerIntervalFromScaled (17/16:ℚ) (11785592585067,11785592585070)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(15547137531913/5000000000000:ℚ), (3178559258507/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(379962649691/250000000000:ℚ), (478822842229/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15547137531913/5000000000000:ℚ) (15198505987640,15198505987643)) (right:=powerIntervalFromScaled (3178559258507/1000000000000:ℚ) (15322330951325,15322330951328)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(190800587/1250000000000:ℚ), (1091100721/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/128:ℚ) (1526404696,1526404699)) (right:=powerIntervalFromScaled (1/16:ℚ) (5455503602,5455503605)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(190800587/625000000000:ℚ), (1091100721/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65435217494013/10000000000000:ℚ), (32721537845917/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000172160183/5000000000000:ℚ), (10000615292211/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65435217494013/10000000000000:ℚ) (20000344320366,20000344320369)) (right:=powerIntervalFromScaled (32721537845917/5000000000000:ℚ) (20001230584419,20001230584422)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(2669299263477/2500000000000:ℚ), (11092322433007/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (133/128:ℚ) (10677197053908,10677197053911)) (right:=powerIntervalFromScaled (17/16:ℚ) (11092322433004,11092322433007)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(10229385404429/5000000000000:ℚ), (10372309763459/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (379962649691/250000000000:ℚ) (20458770808858,20458770808861)) (right:=powerIntervalFromScaled (478822842229/312500000000:ℚ) (20744619526915,20744619526918)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(514697174371/1000000000000:ℚ), (5421793194049/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(5/128:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/128 : ℝ)
  have h46 : (⟨(5/128:ℚ), (5/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(4884495033/1250000000000:ℚ), (39075960267/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/128:ℚ) (39075960264,39075960267)) (right:=powerIntervalFromScaled (5/128:ℚ) (39075960264,39075960267)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (5/128 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (4884495033/1250000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (1/16 : ℝ)
  have h56 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(4364402883/500000000000:ℚ), (87288057663/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (87288057660,87288057663)) (right:=powerIntervalFromScaled (1/16:ℚ) (87288057660,87288057663)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (1/16 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(87288057663/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (5/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(4884495033/1250000000000:ℚ), (87288057663/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(4884495033/625000000000:ℚ), (87288057663/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(16358522744873/5000000000000:ℚ), (1635976231953/500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10000172160183/5000000000000:ℚ) (32717045489746,32717045489749)) (right:=powerIntervalFromScaled (10000615292211/5000000000000:ℚ) (32719524639057,32719524639060)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(2985676037/1250000000000:ℚ), (53359376653/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(5149030532407/10000000000000:ℚ), (5423961911327/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(23890185377/10000000000000:ℚ), (53370048529/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(2547830241939/5000000000000:ℚ), (108001434519/200000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4801303443/500000000000:ℚ), (200218655467/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound12 (t : ℝ) (htI : (⟨(133/128:ℚ), (133/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(14303739/31250000000:ℚ), (4577196491/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-5/128:ℚ), (-5/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/128:ℚ), (5/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5547137531913/5000000000000:ℚ), (11094275063829/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (133/128:ℚ) (11094275063826,11094275063829)) (right:=powerIntervalFromScaled (133/128:ℚ) (11094275063826,11094275063829)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(15547137531913/5000000000000:ℚ), (31094275063829/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(379962649691/250000000000:ℚ), (15198505987643/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15547137531913/5000000000000:ℚ) (15198505987640,15198505987643)) (right:=powerIntervalFromScaled (31094275063829/10000000000000:ℚ) (15198505987640,15198505987643)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(190800587/1250000000000:ℚ), (1526404699/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/128:ℚ) (1526404696,1526404699)) (right:=powerIntervalFromScaled (5/128:ℚ) (1526404696,1526404699)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(190800587/625000000000:ℚ), (1526404699/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65435217494013/10000000000000:ℚ), (32717608747011/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000172160183/5000000000000:ℚ), (2000034432037/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65435217494013/10000000000000:ℚ) (20000344320366,20000344320369)) (right:=powerIntervalFromScaled (32717608747011/5000000000000:ℚ) (20000344320367,20000344320370)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(3040917078007/2000000000000:ℚ), (15204585390039/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(2000434438923/1000000000000:ℚ), (4000868877847/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5999698749/12500000000:ℚ), (-4799758999191/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(123/128:ℚ), (123/128:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(90081303669/62500000000:ℚ), (3603252146761/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(30027101223/62500000000:ℚ), (2402168097841/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(14303739/31250000000:ℚ), (4577196491/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip12 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (133/128 : ℝ)≤t) (hhi : t≤(17/16 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (133/128 : ℝ) (17/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound12 (133/128 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (14303739/31250000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (133/128 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(133/128 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound12 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (4801303443/500000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound13 (t : ℝ) (htI : (⟨(17/16:ℚ), (71/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(6090835169/1000000000000:ℚ), (706087848857/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/64:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (7/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(11785592585067/10000000000000:ℚ), (13248368382037/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (11785592585067,11785592585070)) (right:=powerIntervalFromScaled (71/64:ℚ) (13248368382034,13248368382037)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(31785592585067/10000000000000:ℚ), (33248368382037/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3830582737831/2500000000000:ℚ), (7789421129941/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31785592585067/10000000000000:ℚ) (15322330951324,15322330951327)) (right:=powerIntervalFromScaled (33248368382037/10000000000000:ℚ) (15578842259879,15578842259882)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2727751801/5000000000000:ℚ), (24858101613/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (5455503602,5455503605)) (right:=powerIntervalFromScaled (7/64:ℚ) (24858101610,24858101613)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2727751801/2500000000000:ℚ), (24858101613/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(2617723027673/400000000000:ℚ), (1309637617757/200000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000615292209/5000000000000:ℚ), (1000280306583/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2617723027673/400000000000:ℚ) (20001230584418,20001230584421)) (right:=powerIntervalFromScaled (1309637617757/200000000000:ℚ) (20005606131657,20005606131660)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(2773080608251/2500000000000:ℚ), (11942191217611/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (11092322433004,11092322433007)) (right:=powerIntervalFromScaled (71/64:ℚ) (11942191217608,11942191217611)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(4148923905381/2000000000000:ℚ), (21342002073973/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3830582737831/2500000000000:ℚ) (20744619526905,20744619526908)) (right:=powerIntervalFromScaled (7789421129941/5000000000000:ℚ) (21342002073970,21342002073973)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(2598707092839/5000000000000:ℚ), (23027062419/40000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/16:ℚ), (7/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/16 : ℝ)
  have h46 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(4364402883/500000000000:ℚ), (87288057663/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (87288057660,87288057663)) (right:=powerIntervalFromScaled (1/16:ℚ) (87288057660,87288057663)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (4364402883/500000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (7/64 : ℝ)
  have h56 : (⟨(7/64:ℚ), (7/64:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/64:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(227274071879/10000000000000:ℚ), (113637035941/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/64:ℚ) (227274071879,227274071882)) (right:=powerIntervalFromScaled (7/64:ℚ) (227274071879,227274071882)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (7/64 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(113637035941/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(7/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(4364402883/500000000000:ℚ), (113637035941/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(4364402883/250000000000:ℚ), (113637035941/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(16359762319523/5000000000000:ℚ), (8182941378647/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10000615292209/5000000000000:ℚ) (32719524639046,32719524639049)) (right:=powerIntervalFromScaled (1000280306583/500000000000:ℚ) (32731765514585,32731765514588)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(53335380043/10000000000000:ℚ), (138922600123/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(649936643919/1250000000000:ℚ), (359941769437/625000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(53346047119/10000000000000:ℚ), (34737596161/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(1265135691677/2500000000000:ℚ), (5705722263873/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(6090835169/1000000000000:ℚ), (706087848857/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound13 (t : ℝ) (htI : (⟨(17/16:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(10386317243/10000000000000:ℚ), (2077263451/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(11785592585067/10000000000000:ℚ), (1178559258507/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (11785592585067,11785592585070)) (right:=powerIntervalFromScaled (17/16:ℚ) (11785592585067,11785592585070)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(31785592585067/10000000000000:ℚ), (3178559258507/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3830582737831/2500000000000:ℚ), (478822842229/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31785592585067/10000000000000:ℚ) (15322330951324,15322330951327)) (right:=powerIntervalFromScaled (3178559258507/1000000000000:ℚ) (15322330951325,15322330951328)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2727751801/5000000000000:ℚ), (1091100721/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (5455503602,5455503605)) (right:=powerIntervalFromScaled (1/16:ℚ) (5455503602,5455503605)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2727751801/2500000000000:ℚ), (1091100721/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(2617723027673/400000000000:ℚ), (32721537845917/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000615292209/5000000000000:ℚ), (10000615292211/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2617723027673/400000000000:ℚ) (20001230584418,20001230584421)) (right:=powerIntervalFromScaled (32721537845917/5000000000000:ℚ) (20001230584419,20001230584422)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1916057485463/1250000000000:ℚ), (15328459883709/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(10002615415267/5000000000000:ℚ), (20005230830539/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-935354189367/2000000000000:ℚ), (-187070837873/400000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(15/16:ℚ), (15/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(7030735896117/5000000000000:ℚ), (7030735896119/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2343578632039/5000000000000:ℚ), (58589465801/125000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(10386317243/10000000000000:ℚ), (2077263451/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip13 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (17/16 : ℝ)≤t) (hhi : t≤(71/64 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (17/16 : ℝ) (71/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound13 (17/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (10386317243/10000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (17/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(17/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound13 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (6090835169/1000000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound14 (t : ℝ) (htI : (⟨(71/64:ℚ), (37/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(181760806283/10000000000000:ℚ), (869950175523/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-5/32:ℚ), (-7/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/64:ℚ), (5/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6624184191017/5000000000000:ℚ), (1482075168657/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71/64:ℚ) (13248368382034,13248368382037)) (right:=powerIntervalFromScaled (37/32:ℚ) (14820751686567,14820751686570)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(16624184191017/5000000000000:ℚ), (3482075168657/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7789421129939/5000000000000:ℚ), (15846752457383/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16624184191017/5000000000000:ℚ) (15578842259878,15578842259881)) (right:=powerIntervalFromScaled (3482075168657/1000000000000:ℚ) (15846752457380,15846752457383)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2485810161/1000000000000:ℚ), (65351004963/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/64:ℚ) (24858101610,24858101613)) (right:=powerIntervalFromScaled (5/32:ℚ) (65351004960,65351004963)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2485810161/500000000000:ℚ), (65351004963/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65481880887841/10000000000000:ℚ), (1311257333891/200000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2500700766457/1250000000000:ℚ), (2001473255921/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65481880887841/10000000000000:ℚ) (20005606131656,20005606131659)) (right:=powerIntervalFromScaled (1311257333891/200000000000:ℚ) (20014732559207,20014732559210)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1492773902201/1250000000000:ℚ), (12817947404601/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71/64:ℚ) (11942191217608,11942191217611)) (right:=powerIntervalFromScaled (37/32:ℚ) (12817947404598,12817947404601)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(533550051849/250000000000:ℚ), (21973430695169/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7789421129939/5000000000000:ℚ) (21342002073960,21342002073963)) (right:=powerIntervalFromScaled (15846752457383/10000000000000:ℚ) (21973430695166,21973430695169)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1086966471761/2000000000000:ℚ), (1501493083941/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(7/64:ℚ), (5/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/64 : ℝ)
  have h46 : (⟨(7/64:ℚ), (7/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(227274071879/10000000000000:ℚ), (113637035941/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/64:ℚ) (227274071879,227274071882)) (right:=powerIntervalFromScaled (7/64:ℚ) (227274071879,227274071882)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (7/64 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (227274071879/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (5/32 : ℝ)
  have h56 : (⟨(5/32:ℚ), (5/32:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/32:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(418246431749/10000000000000:ℚ), (52280803969/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/32:ℚ) (418246431749,418246431752)) (right:=powerIntervalFromScaled (5/32:ℚ) (418246431749,418246431752)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (5/32 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(52280803969/1250000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (7/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(5/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(227274071879/10000000000000:ℚ), (52280803969/1250000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(227274071879/5000000000000:ℚ), (52280803969/625000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(16365882757287/5000000000000:ℚ), (6551460680337/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2500700766457/1250000000000:ℚ) (32731765514574,32731765514577)) (right:=powerIntervalFromScaled (2001473255921/1000000000000:ℚ) (32757303401682,32757303401685)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(34690595421/2500000000000:ℚ), (51111991691/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(1359251572937/2500000000000:ℚ), (6008374724699/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(1734876677/125000000000:ℚ), (255611070447/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(5181395221301/10000000000000:ℚ), (5869584590539/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(181760806283/10000000000000:ℚ), (869950175523/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound14 (t : ℝ) (htI : (⟨(71/64:ℚ), (71/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(441655387/156250000000:ℚ), (1413297239/500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/64:ℚ), (-7/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/64:ℚ), (7/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6624184191017/5000000000000:ℚ), (13248368382037/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71/64:ℚ) (13248368382034,13248368382037)) (right:=powerIntervalFromScaled (71/64:ℚ) (13248368382034,13248368382037)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(16624184191017/5000000000000:ℚ), (33248368382037/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7789421129939/5000000000000:ℚ), (7789421129941/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16624184191017/5000000000000:ℚ) (15578842259878,15578842259881)) (right:=powerIntervalFromScaled (33248368382037/10000000000000:ℚ) (15578842259879,15578842259882)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2485810161/1000000000000:ℚ), (24858101613/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/64:ℚ) (24858101610,24858101613)) (right:=powerIntervalFromScaled (7/64:ℚ) (24858101610,24858101613)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2485810161/500000000000:ℚ), (24858101613/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65481880887841/10000000000000:ℚ), (1309637617757/200000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2500700766457/1250000000000:ℚ), (1000280306583/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65481880887841/10000000000000:ℚ) (20005606131656,20005606131659)) (right:=powerIntervalFromScaled (1309637617757/200000000000:ℚ) (20005606131657,20005606131660)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(15585073796781/10000000000000:ℚ), (7792536898393/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(10004803626441/5000000000000:ℚ), (20009607252887/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2212266728053/5000000000000:ℚ), (-138266670503/312500000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(57/64:ℚ), (57/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(6679199101311/5000000000000:ℚ), (6679199101313/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2226399700437/5000000000000:ℚ), (1113199850219/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(441655387/156250000000:ℚ), (1413297239/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip14 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (71/64 : ℝ)≤t) (hhi : t≤(37/32 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (71/64 : ℝ) (37/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound14 (71/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (441655387/156250000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (71/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(71/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound14 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (181760806283/10000000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound15 (t : ℝ) (htI : (⟨(37/32:ℚ), (5/4:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-75485481247/10000000000000:ℚ), (706860630273/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/4:ℚ), (-5/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/32:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(14820751686567/10000000000000:ℚ), (732295097343/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/32:ℚ) (14820751686567,14820751686570)) (right:=powerIntervalFromScaled (5/4:ℚ) (18307377433572,18307377433575)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(34820751686567/10000000000000:ℚ), (1532295097343/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(792337622869/500000000000:ℚ), (4103678928299/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34820751686567/10000000000000:ℚ) (15846752457380,15846752457383)) (right:=powerIntervalFromScaled (1532295097343/400000000000:ℚ) (16414715713193,16414715713196)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(408443781/62500000000:ℚ), (233570195101/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/32:ℚ) (65351004960,65351004963)) (right:=powerIntervalFromScaled (1/4:ℚ) (233570195098,233570195101)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(408443781/31250000000:ℚ), (233570195101/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65562866694541/10000000000000:ℚ), (32949652537413/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10007366279603/5000000000000:ℚ), (20052570402041/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65562866694541/10000000000000:ℚ) (20014732559206,20014732559209)) (right:=powerIntervalFromScaled (32949652537413/5000000000000:ℚ) (20052570402038,20052570402041)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(6408973702299/5000000000000:ℚ), (732295097343/500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/32:ℚ) (12817947404598,12817947404601)) (right:=powerIntervalFromScaled (5/4:ℚ) (14645901946857,14645901946860)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(21973430695159/10000000000000:ℚ), (1166860824851/500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (792337622869/500000000000:ℚ) (21973430695159,21973430695162)) (right:=powerIntervalFromScaled (4103678928299/2500000000000:ℚ) (23337216497017,23337216497020)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1373122990721/2500000000000:ℚ), (1333055556963/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(5/32:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/32 : ℝ)
  have h46 : (⟨(5/32:ℚ), (5/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(418246431749/10000000000000:ℚ), (52280803969/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/32:ℚ) (418246431749,418246431752)) (right:=powerIntervalFromScaled (5/32:ℚ) (418246431749,418246431752)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (5/32 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (418246431749/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (1/4 : ℝ)
  have h56 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(186856156079/2000000000000:ℚ), (467140390199/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (934280780395,934280780398)) (right:=powerIntervalFromScaled (1/4:ℚ) (934280780395,934280780398)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (1/4 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(467140390199/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (5/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/4 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(418246431749/10000000000000:ℚ), (467140390199/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(418246431749/5000000000000:ℚ), (467140390199/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(32757303401671/10000000000000:ℚ), (16431635384791/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10007366279603/5000000000000:ℚ) (32757303401671,32757303401674)) (right:=powerIntervalFromScaled (20052570402041/10000000000000:ℚ) (32863270769579,32863270769582)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(50907462581/2000000000000:ℚ), (570425940709/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(5494688959669/10000000000000:ℚ), (6667943895929/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(254588220367/10000000000000:ℚ), (285270012949/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(4924148933771/10000000000000:ℚ), (3206677837781/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(-75485481247/10000000000000:ℚ), (706860630273/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound15 (t : ℝ) (htI : (⟨(77/64:ℚ), (77/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(41050599617/5000000000000:ℚ), (16420239849/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-13/64:ℚ), (-13/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/64:ℚ), (13/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(8253005604963/5000000000000:ℚ), (16506011209929/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77/64:ℚ) (16506011209926,16506011209929)) (right:=powerIntervalFromScaled (77/64:ℚ) (16506011209926,16506011209929)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(18253005604963/5000000000000:ℚ), (36506011209929/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(403138746479/250000000000:ℚ), (16125549859163/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18253005604963/5000000000000:ℚ) (16125549859160,16125549859163)) (right:=powerIntervalFromScaled (36506011209929/10000000000000:ℚ) (16125549859160,16125549859163)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(66528657469/5000000000000:ℚ), (133057314941/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/64:ℚ) (133057314938,133057314941)) (right:=powerIntervalFromScaled (13/64:ℚ) (133057314938,133057314941)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(66528657469/2500000000000:ℚ), (133057314941/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65698279314497/10000000000000:ℚ), (32849139657253/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20029976559019/10000000000000:ℚ), (20029976559023/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65698279314497/10000000000000:ℚ) (20029976559019,20029976559022)) (right:=powerIntervalFromScaled (32849139657253/5000000000000:ℚ) (20029976559020,20029976559023)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16132000079103/10000000000000:ℚ), (16132000079107/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(2003398255433/1000000000000:ℚ), (4006796510867/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-121936952351/312500000000:ℚ), (-3901982475223/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(51/64:ℚ), (51/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(11952251023399/10000000000000:ℚ), (5976125511701/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1992041837233/5000000000000:ℚ), (996020918617/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(41050599617/5000000000000:ℚ), (16420239849/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip15 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (37/32 : ℝ)≤t) (hhi : t≤(5/4 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (37/32 : ℝ) (5/4 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound15 (77/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (41050599617/5000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (77/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(37/32 : ℝ)) hi
    (L:=(706860630273/5000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound15 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-75485481247/10000000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(706860630273/5000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((37/32 : ℝ)+(5/4 : ℝ))/2=(77/64 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound16 (t : ℝ) (htI : (⟨(5/4:ℚ), (43/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-79900627863/10000000000000:ℚ), (1539880487093/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-11/32:ℚ), (-1/4:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/4:ℚ), (11/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(4576844358393/2500000000000:ℚ), (22271172071259/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (18307377433572,18307377433575)) (right:=powerIntervalFromScaled (43/32:ℚ) (22271172071256,22271172071259)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(9576844358393/2500000000000:ℚ), (42271172071259/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(2051839464149/1250000000000:ℚ), (17022081011859/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9576844358393/2500000000000:ℚ) (16414715713192,16414715713195)) (right:=powerIntervalFromScaled (42271172071259/10000000000000:ℚ) (17022081011856,17022081011859)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(116785097549/5000000000000:ℚ), (55362760339/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (233570195098,233570195101)) (right:=powerIntervalFromScaled (11/32:ℚ) (553627603387,553627603390)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(116785097549/2500000000000:ℚ), (55362760339/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(65899305074817/10000000000000:ℚ), (16634854972851/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20052570402037/10000000000000:ℚ), (20124226280831/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65899305074817/10000000000000:ℚ) (20052570402037,20052570402040)) (right:=powerIntervalFromScaled (16634854972851/2500000000000:ℚ) (20124226280828,20124226280831)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(14645901946857/10000000000000:ℚ), (16573895494891/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (14645901946857,14645901946860)) (right:=powerIntervalFromScaled (43/32:ℚ) (16573895494888,16573895494891)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(1458576031063/625000000000:ℚ), (24833139991417/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2051839464149/1250000000000:ℚ) (23337216497008,23337216497011)) (right:=powerIntervalFromScaled (17022081011859/10000000000000:ℚ) (24833139991414,24833139991417)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(5897724553527/10000000000000:ℚ), (7101916159117/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/4:ℚ), (11/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/4 : ℝ)
  have h46 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(186856156079/2000000000000:ℚ), (467140390199/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (934280780395,934280780398)) (right:=powerIntervalFromScaled (1/4:ℚ) (934280780395,934280780398)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/4 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (186856156079/2000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (11/32 : ℝ)
  have h56 : (⟨(11/32:ℚ), (11/32:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/32:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(805276514019/5000000000000:ℚ), (1610553028041/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/32:ℚ) (1610553028038,1610553028041)) (right:=powerIntervalFromScaled (11/32:ℚ) (1610553028038,1610553028041)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (11/32 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(1610553028041/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/4 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(11/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(186856156079/2000000000000:ℚ), (1610553028041/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(186856156079/1000000000000:ℚ), (1610553028041/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(1026977211549/312500000000:ℚ), (6612867393049/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20052570402037/10000000000000:ℚ) (32863270769568,32863270769571)) (right:=powerIntervalFromScaled (20124226280831/10000000000000:ℚ) (33064336965242,33064336965245)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(565128997673/10000000000000:ℚ), (980153825427/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(1475020910837/2500000000000:ℚ), (7104756925581/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(35327626467/625000000000:ℚ), (980349856193/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(983946757431/2000000000000:ℚ), (6539514902109/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(-79900627863/10000000000000:ℚ), (1539880487093/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound16 (t : ℝ) (htI : (⟨(83/64:ℚ), (83/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(148125924441/10000000000000:ℚ), (148125924453/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-19/64:ℚ), (-19/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(19/64:ℚ), (19/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(20228044521883/10000000000000:ℚ), (10114022260943/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83/64:ℚ) (20228044521883,20228044521886)) (right:=powerIntervalFromScaled (83/64:ℚ) (20228044521883,20228044521886)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(40228044521883/10000000000000:ℚ), (20114022260943/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(16713730802907/10000000000000:ℚ), (16713730802911/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40228044521883/10000000000000:ℚ) (16713730802907,16713730802910)) (right:=powerIntervalFromScaled (20114022260943/5000000000000:ℚ) (16713730802908,16713730802911)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(186056365671/5000000000000:ℚ), (74422546269/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/64:ℚ) (372112731342,372112731345)) (right:=powerIntervalFromScaled (19/64:ℚ) (372112731342,372112731345)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(186056365671/2500000000000:ℚ), (74422546269/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(13235278029461/2000000000000:ℚ), (33088195073657/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10041820795261/5000000000000:ℚ), (10041820795263/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13235278029461/2000000000000:ℚ) (20083641590522,20083641590525)) (right:=powerIntervalFromScaled (33088195073657/5000000000000:ℚ) (20083641590523,20083641590526)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(4180104073807/2500000000000:ℚ), (16720416295233/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(502191457971/250000000000:ℚ), (4017531663769/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-3367242023617/10000000000000:ℚ), (-3367242023607/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(45/64:ℚ), (45/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(421844153767/400000000000:ℚ), (5273051922089/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1757683974029/5000000000000:ℚ), (175768397403/500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(148125924441/10000000000000:ℚ), (148125924453/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip16 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (5/4 : ℝ)≤t) (hhi : t≤(43/32 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (5/4 : ℝ) (43/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound16 (83/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (148125924441/10000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (83/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(5/4 : ℝ)) hi
    (L:=(1539880487093/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound16 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-79900627863/10000000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(1539880487093/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((5/4 : ℝ)+(43/32 : ℝ))/2=(83/64 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound17 (t : ℝ) (htI : (⟨(43/32:ℚ), (23/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-40921692319/2000000000000:ℚ), (1528224082387/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/16:ℚ), (-11/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(11/32:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2783896508907/1250000000000:ℚ), (5347456720097/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43/32:ℚ) (22271172071256,22271172071259)) (right:=powerIntervalFromScaled (23/16:ℚ) (26737283600482,26737283600485)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5283896508907/1250000000000:ℚ), (9347456720097/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3404416202371/2000000000000:ℚ), (883239116931/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5283896508907/1250000000000:ℚ) (17022081011855,17022081011858)) (right:=powerIntervalFromScaled (9347456720097/2000000000000:ℚ) (17664782338617,17664782338620)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(553627603387/10000000000000:ℚ), (1064266851403/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/32:ℚ) (553627603387,553627603390)) (right:=powerIntervalFromScaled (7/16:ℚ) (1064266851400,1064266851403)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(553627603387/5000000000000:ℚ), (1064266851403/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(13307883978279/2000000000000:ℚ), (6756069838743/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20124226280827/10000000000000:ℚ), (20237655356623/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13307883978279/2000000000000:ℚ) (20124226280827,20124226280830)) (right:=powerIntervalFromScaled (6756069838743/1000000000000:ℚ) (20237655356620,20237655356623)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(2071736936861/1250000000000:ℚ), (2324981182651/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43/32:ℚ) (16573895494888,16573895494891)) (right:=powerIntervalFromScaled (23/16:ℚ) (18599849461205,18599849461208)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(6208284997851/2500000000000:ℚ), (13228944094691/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3404416202371/2000000000000:ℚ) (24833139991404,24833139991407)) (right:=powerIntervalFromScaled (883239116931/500000000000:ℚ) (26457888189379,26457888189382)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3132127435163/5000000000000:ℚ), (187248264493/250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(11/32:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (11/32 : ℝ)
  have h46 : (⟨(11/32:ℚ), (11/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(805276514019/5000000000000:ℚ), (1610553028041/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/32:ℚ) (1610553028038,1610553028041)) (right:=powerIntervalFromScaled (11/32:ℚ) (1610553028038,1610553028041)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (11/32 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (805276514019/5000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (7/16 : ℝ)
  have h56 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/16:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(121630497303/500000000000:ℚ), (2432609946063/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (2432609946060,2432609946063)) (right:=powerIntervalFromScaled (7/16:ℚ) (2432609946060,2432609946063)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (7/16 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(2432609946063/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (11/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(7/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(805276514019/5000000000000:ℚ), (2432609946063/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(805276514019/2500000000000:ℚ), (2432609946063/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(33064336965231/10000000000000:ℚ), (33383658925357/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20124226280827/10000000000000:ℚ) (33064336965231,33064336965234)) (right:=powerIntervalFromScaled (20237655356623/10000000000000:ℚ) (33383658925354,33383658925357)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(482437539767/5000000000000:ℚ), (45982510337/312500000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(3133380286137/5000000000000:ℚ), (468307909497/625000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(965068054549/10000000000000:ℚ), (1471734618851/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(4795025953423/10000000000000:ℚ), (6527858497403/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(-40921692319/2000000000000:ℚ), (1528224082387/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound17 (t : ℝ) (htI : (⟨(89/64:ℚ), (89/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(26692451173/1250000000000:ℚ), (53384902349/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-25/64:ℚ), (-25/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(25/64:ℚ), (25/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6109971678749/2500000000000:ℚ), (24439886714999/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89/64:ℚ) (24439886714996,24439886714999)) (right:=powerIntervalFromScaled (89/64:ℚ) (24439886714996,24439886714999)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(11109971678749/2500000000000:ℚ), (44439886714999/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(17339261896413/10000000000000:ℚ), (17339261896417/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11109971678749/2500000000000:ℚ) (17339261896413,17339261896416)) (right:=powerIntervalFromScaled (44439886714999/10000000000000:ℚ) (17339261896414,17339261896417)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(391417012939/5000000000000:ℚ), (782834025881/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/64:ℚ) (782834025878,782834025881)) (right:=powerIntervalFromScaled (25/64:ℚ) (782834025878,782834025881)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(391417012939/2500000000000:ℚ), (782834025881/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(66997832736377/10000000000000:ℚ), (33498916368193/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20175275158401/10000000000000:ℚ), (4035055031681/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (66997832736377/10000000000000:ℚ) (20175275158401,20175275158404)) (right:=powerIntervalFromScaled (33498916368193/5000000000000:ℚ) (20175275158402,20175275158405)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(17346197601171/10000000000000:ℚ), (2168274700147/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(2522413776679/1250000000000:ℚ), (20179310213437/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1416556306133/5000000000000:ℚ), (-88534769133/312500000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(39/64:ℚ), (39/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1142494583119/1250000000000:ℚ), (1827991332991/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(60933044433/200000000000:ℚ), (761663055413/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(26692451173/1250000000000:ℚ), (53384902349/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip17 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (43/32 : ℝ)≤t) (hhi : t≤(23/16 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (43/32 : ℝ) (23/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound17 (89/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (26692451173/1250000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (89/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(43/32 : ℝ)) hi
    (L:=(1528224082387/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound17 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-40921692319/2000000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(1528224082387/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((43/32 : ℝ)+(23/16 : ℝ))/2=(89/64 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound18 (t : ℝ) (htI : (⟨(23/16:ℚ), (13/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-23376444551/156250000000:ℚ), (2261189914859/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-5/8:ℚ), (-7/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/16:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(13368641800241/5000000000000:ℚ), (37274568101241/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (26737283600482,26737283600485)) (right:=powerIntervalFromScaled (13/8:ℚ) (37274568101238,37274568101241)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(23368641800241/5000000000000:ℚ), (57274568101241/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(17664782338617/10000000000000:ℚ), (595032560557/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23368641800241/5000000000000:ℚ) (17664782338617,17664782338620)) (right:=powerIntervalFromScaled (57274568101241/10000000000000:ℚ) (19041041937821,19041041937824)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(5321334257/50000000000:ℚ), (2797917128651/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (1064266851400,1064266851403)) (right:=powerIntervalFromScaled (5/8:ℚ) (2797917128648,2797917128651)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(5321334257/25000000000:ℚ), (2797917128651/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(67560698387421/10000000000000:ℚ), (35513999470963/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20237655356619/10000000000000:ℚ), (10307436334571/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67560698387421/10000000000000:ℚ) (20237655356619,20237655356622)) (right:=powerIntervalFromScaled (35513999470963/5000000000000:ℚ) (20614872669139,20614872669142)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3719969892241/2000000000000:ℚ), (2293819575461/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (18599849461205,18599849461208)) (right:=powerIntervalFromScaled (13/8:ℚ) (22938195754607,22938195754610)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(26457888189371/10000000000000:ℚ), (3007953466427/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17664782338617/10000000000000:ℚ) (26457888189371,26457888189374)) (right:=powerIntervalFromScaled (595032560557/312500000000:ℚ) (30079534664267,30079534664270)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3091778125693/5000000000000:ℚ), (541856260183/625000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(7/16:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/16 : ℝ)
  have h46 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(121630497303/500000000000:ℚ), (2432609946063/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (2432609946060,2432609946063)) (right:=powerIntervalFromScaled (7/16:ℚ) (2432609946060,2432609946063)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (7/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (121630497303/500000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (5/8 : ℝ)
  have h56 : (⟨(5/8:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/8:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(2238333702919/5000000000000:ℚ), (4476667405841/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (4476667405838,4476667405841)) (right:=powerIntervalFromScaled (5/8:ℚ) (4476667405838,4476667405841)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (5/8 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(4476667405841/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (7/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(5/8 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(121630497303/500000000000:ℚ), (4476667405841/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(121630497303/250000000000:ℚ), (4476667405841/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(33383658925343/10000000000000:ℚ), (1722736785279/500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20237655356619/10000000000000:ℚ) (33383658925343,33383658925346)) (right:=powerIntervalFromScaled (10307436334571/5000000000000:ℚ) (34454735705577,34454735705580)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(1412061300859/10000000000000:ℚ), (670487829967/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(3093014836943/5000000000000:ℚ), (4336584021497/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(1412343713119/10000000000000:ℚ), (670621927533/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(1751770981877/5000000000000:ℚ), (58086594639/80000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(-23376444551/156250000000:ℚ), (2261189914859/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound18 (t : ℝ) (htI : (⟨(49/32:ℚ), (49/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(17896021687/625000000000:ℚ), (143168173501/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-17/32:ℚ), (-17/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(17/32:ℚ), (17/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(31730355336469/10000000000000:ℚ), (3966294417059/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (49/32:ℚ) (31730355336469,31730355336472)) (right:=powerIntervalFromScaled (49/32:ℚ) (31730355336469,31730355336472)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(51730355336469/10000000000000:ℚ), (6466294417059/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(9169480122997/5000000000000:ℚ), (18338960245997/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (51730355336469/10000000000000:ℚ) (18338960245994,18338960245997)) (right:=powerIntervalFromScaled (6466294417059/1250000000000:ℚ) (18338960245994,18338960245997)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(180119252387/1000000000000:ℚ), (1801192523873/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/32:ℚ) (1801192523870,1801192523873)) (right:=powerIntervalFromScaled (17/32:ℚ) (1801192523870,1801192523873)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(180119252387/500000000000:ℚ), (1801192523873/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(69034549732361/10000000000000:ℚ), (6903454973237/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2039945822349/1000000000000:ℚ), (10199729111747/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (69034549732361/10000000000000:ℚ) (20399458223490,20399458223493)) (right:=powerIntervalFromScaled (6903454973237/1000000000000:ℚ) (20399458223491,20399458223494)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(4586573957523/2500000000000:ℚ), (1146643489381/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(10201769057567/5000000000000:ℚ), (20403538115139/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2057242285047/10000000000000:ℚ), (-1028621142519/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(15/32:ℚ), (15/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(7030735896117/10000000000000:ℚ), (7030735896119/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2343578632039/10000000000000:ℚ), (58589465801/250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(17896021687/625000000000:ℚ), (143168173501/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip18 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (23/16 : ℝ)≤t) (hhi : t≤(13/8 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (23/16 : ℝ) (13/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound18 (49/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (17896021687/625000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (49/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(23/16 : ℝ)) hi
    (L:=(2261189914859/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound18 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-23376444551/156250000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(2261189914859/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((23/16 : ℝ)+(13/8 : ℝ))/2=(49/32 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound19 (t : ℝ) (htI : (⟨(13/8:ℚ), (29/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-471064525637/2000000000000:ℚ), (1721946021191/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-13/16:ℚ), (-5/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/8:ℚ), (13/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(18637284050619/5000000000000:ℚ), (10022208119173/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (37274568101238,37274568101241)) (right:=powerIntervalFromScaled (29/16:ℚ) (50111040595862,50111040595865)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(28637284050619/5000000000000:ℚ), (14022208119173/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(952052096891/500000000000:ℚ), (5129066336837/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28637284050619/5000000000000:ℚ) (19041041937820,19041041937823)) (right:=powerIntervalFromScaled (14022208119173/2000000000000:ℚ) (20516265347345,20516265347348)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(349739641081/1250000000000:ℚ), (569667353677/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (2797917128648,2797917128651)) (right:=powerIntervalFromScaled (13/16:ℚ) (5696673536767,5696673536770)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(349739641081/625000000000:ℚ), (569667353677/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(71027998941917/10000000000000:ℚ), (19206377939541/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10307436334569/5000000000000:ℚ), (2652557433051/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71027998941917/10000000000000:ℚ) (20614872669138,20614872669141)) (right:=powerIntervalFromScaled (19206377939541/2500000000000:ℚ) (21220459464405,21220459464408)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(22938195754607/10000000000000:ℚ), (27647470673581/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (22938195754607,22938195754610)) (right:=powerIntervalFromScaled (29/16:ℚ) (27647470673578,27647470673581)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(469992729129/156250000000:ℚ), (34173393358331/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (952052096891/500000000000:ℚ) (30079534664256,30079534664259)) (right:=powerIntervalFromScaled (5129066336837/2500000000000:ℚ) (34173393358328,34173393358331)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(167807419021/250000000000:ℚ), (367658223203/400000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(5/8:ℚ), (13/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/8 : ℝ)
  have h46 : (⟨(5/8:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(2238333702919/5000000000000:ℚ), (4476667405841/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (4476667405838,4476667405841)) (right:=powerIntervalFromScaled (5/8:ℚ) (4476667405838,4476667405841)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (5/8 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (2238333702919/5000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (13/16 : ℝ)
  have h56 : (⟨(13/16:ℚ), (13/16:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13/16:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(7011290506791/10000000000000:ℚ), (3505645253397/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/16:ℚ) (7011290506791,7011290506794)) (right:=powerIntervalFromScaled (13/16:ℚ) (7011290506791,7011290506794)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (13/16 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(3505645253397/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (5/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(13/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(2238333702919/5000000000000:ℚ), (3505645253397/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(2238333702919/2500000000000:ℚ), (3505645253397/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(17227367852783/5000000000000:ℚ), (18101755027273/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10307436334569/5000000000000:ℚ) (34454735705566,34454735705569)) (right:=powerIntervalFromScaled (2652557433051/1250000000000:ℚ) (36203510054543,36203510054546)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(2473057114679/10000000000000:ℚ), (2034927960763/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(839372709943/1250000000000:ℚ), (2298783040577/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(2473551726101/10000000000000:ℚ), (4070669892711/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(2644311786833/10000000000000:ℚ), (6721580436207/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(-471064525637/2000000000000:ℚ), (1721946021191/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound19 (t : ℝ) (htI : (⟨(55/32:ℚ), (55/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(72481016329/2500000000000:ℚ), (289924065327/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-23/32:ℚ), (-23/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(23/32:ℚ), (23/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(8678735305737/2000000000000:ℚ), (2712104783043/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55/32:ℚ) (43393676528685,43393676528688)) (right:=powerIntervalFromScaled (55/32:ℚ) (43393676528685,43393676528688)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12678735305737/2000000000000:ℚ), (3962104783043/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(4941945138731/2500000000000:ℚ), (1235486284683/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12678735305737/2000000000000:ℚ) (19767780554924,19767780554927)) (right:=powerIntervalFromScaled (3962104783043/625000000000:ℚ) (19767780554925,19767780554928)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(255391248797/625000000000:ℚ), (817251996151/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/32:ℚ) (4086259980752,4086259980755)) (right:=powerIntervalFromScaled (23/32:ℚ) (4086259980752,4086259980755)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(255391248797/312500000000:ℚ), (817251996151/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(588837477169/80000000000:ℚ), (36802342323067/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20887733234401/10000000000000:ℚ), (4177546646881/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (588837477169/80000000000:ℚ) (20887733234401,20887733234404)) (right:=powerIntervalFromScaled (36802342323067/5000000000000:ℚ) (20887733234402,20887733234405)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(3955137533429/2000000000000:ℚ), (395513753343/200000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(20891910781047/10000000000000:ℚ), (5222977695263/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1116223113907/10000000000000:ℚ), (-1116223113897/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/32:ℚ), (9/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(421844153767/1000000000000:ℚ), (527305192209/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1406147179223/10000000000000:ℚ), (175768397403/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(72481016329/2500000000000:ℚ), (289924065327/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip19 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (13/8 : ℝ)≤t) (hhi : t≤(29/16 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (13/8 : ℝ) (29/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound19 (55/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (72481016329/2500000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (55/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(13/8 : ℝ)) hi
    (L:=(471064525637/2000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound19 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-471064525637/2000000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(1721946021191/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((13/8 : ℝ)+(29/16 : ℝ))/2=(55/32 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound20 (t : ℝ) (htI : (⟨(29/16:ℚ), (61/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-258524347343/1250000000000:ℚ), (68722692421/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-29/32:ℚ), (-13/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/16:ℚ), (29/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(25055520297931/5000000000000:ℚ), (28724826617047/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/16:ℚ) (50111040595862,50111040595865)) (right:=powerIntervalFromScaled (61/32:ℚ) (57449653234091,57449653234094)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(35055520297931/5000000000000:ℚ), (38724826617047/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(4103253069469/2000000000000:ℚ), (21283912643387/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35055520297931/5000000000000:ℚ) (20516265347345,20516265347348)) (right:=powerIntervalFromScaled (38724826617047/5000000000000:ℚ) (21283912643384,21283912643387)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(5696673536767/10000000000000:ℚ), (7658472073697/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/16:ℚ) (5696673536767,5696673536770)) (right:=powerIntervalFromScaled (29/32:ℚ) (7658472073694,7658472073697)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(5696673536767/5000000000000:ℚ), (7658472073697/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(15365102351631/2000000000000:ℚ), (40374554416009/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4244091892881/2000000000000:ℚ), (10807050404677/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15365102351631/2000000000000:ℚ) (21220459464405,21220459464408)) (right:=powerIntervalFromScaled (40374554416009/5000000000000:ℚ) (21614100809351,21614100809354)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(13823735336789/5000000000000:ℚ), (602750460161/200000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/16:ℚ) (27647470673578,27647470673581)) (right:=powerIntervalFromScaled (61/32:ℚ) (30137523008047,30137523008050)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(34173393358319/10000000000000:ℚ), (7277764622679/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4103253069469/2000000000000:ℚ) (34173393358319,34173393358322)) (right:=powerIntervalFromScaled (21283912643387/10000000000000:ℚ) (36388823113392,36388823113395)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(7597791933919/10000000000000:ℚ), (8819002166993/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(13/16:ℚ), (29/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (13/16 : ℝ)
  have h46 : (⟨(13/16:ℚ), (13/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(7011290506791/10000000000000:ℚ), (3505645253397/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/16:ℚ) (7011290506791,7011290506794)) (right:=powerIntervalFromScaled (13/16:ℚ) (7011290506791,7011290506794)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (13/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (7011290506791/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (29/32 : ℝ)
  have h56 : (⟨(29/32:ℚ), (29/32:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29/32:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(528170487841/625000000000:ℚ), (8450727805459/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/32:ℚ) (8450727805456,8450727805459)) (right:=powerIntervalFromScaled (29/32:ℚ) (8450727805456,8450727805459)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (29/32 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(8450727805459/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (13/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(29/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(7011290506791/10000000000000:ℚ), (8450727805459/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(7011290506791/5000000000000:ℚ), (8450727805459/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(18101755027267/5000000000000:ℚ), (9339864464439/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4244091892881/2000000000000:ℚ) (36203510054534,36203510054537)) (right:=powerIntervalFromScaled (10807050404677/5000000000000:ℚ) (37359457857753,37359457857756)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(938355494007/2500000000000:ℚ), (4668457722873/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(1900207762673/2500000000000:ℚ), (441126488393/500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(3754172660423/10000000000000:ℚ), (2334695707209/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(1465719818137/5000000000000:ℚ), (5068357107437/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(-258524347343/1250000000000:ℚ), (68722692421/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound20 (t : ℝ) (htI : (⟨(119/64:ℚ), (119/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(195342570683/10000000000000:ℚ), (195342570693/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-55/64:ℚ), (-55/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(55/64:ℚ), (55/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(13425316859337/2500000000000:ℚ), (53701267437351/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (119/64:ℚ) (53701267437348,53701267437351)) (right:=powerIntervalFromScaled (119/64:ℚ) (53701267437348,53701267437351)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(18425316859337/2500000000000:ℚ), (73701267437351/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(20897842895897/10000000000000:ℚ), (208978428959/100000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18425316859337/2500000000000:ℚ) (20897842895897,20897842895900)) (right:=powerIntervalFromScaled (73701267437351/10000000000000:ℚ) (20897842895897,20897842895900)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(3315928545069/5000000000000:ℚ), (6631857090141/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55/64:ℚ) (6631857090138,6631857090141)) (right:=powerIntervalFromScaled (55/64:ℚ) (6631857090138,6631857090141)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(3315928545069/2500000000000:ℚ), (6631857090141/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(78695878864897/10000000000000:ℚ), (39347939432453/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10704825560877/5000000000000:ℚ), (10704825560879/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (78695878864897/10000000000000:ℚ) (21409651121754,21409651121757)) (right:=powerIntervalFromScaled (39347939432453/5000000000000:ℚ) (21409651121755,21409651121758)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(4181240406611/2000000000000:ℚ), (20906202033059/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(10706966525989/5000000000000:ℚ), (21413933051983/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-31733188683/625000000000:ℚ), (-507731018919/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/64:ℚ), (9/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(421844153767/2000000000000:ℚ), (527305192209/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(703073589611/10000000000000:ℚ), (175768397403/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(195342570683/10000000000000:ℚ), (195342570693/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip20 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (29/16 : ℝ)≤t) (hhi : t≤(61/32 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (29/16 : ℝ) (61/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound20 (119/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (195342570683/10000000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (119/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(29/16 : ℝ)) hi
    (L:=(258524347343/1250000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound20 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-258524347343/1250000000000 : ℝ)≤cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(68722692421/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((29/16 : ℝ)+(61/32 : ℝ))/2=(119/64 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound21 (t : ℝ) (htI : (⟨(61/32:ℚ), (2:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-513200201297/2000000000000:ℚ), (-186061255483/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1:ℚ), (-29/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(29/32:ℚ), (1:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(57449653234091/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61/32:ℚ) (57449653234091,57449653234094)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(77449653234091/10000000000000:ℚ), (5339510292789/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(21283912643383/10000000000000:ℚ), (22068445281317/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77449653234091/10000000000000:ℚ) (21283912643383,21283912643386)) (right:=powerIntervalFromScaled (5339510292789/625000000000:ℚ) (22068445281314,22068445281317)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(3829236036847/5000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/32:ℚ) (7658472073694,7658472073697)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(3829236036847/2500000000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(80749108832009/10000000000000:ℚ), (21358041171157/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(432282016187/200000000000:ℚ), (22068445281317/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80749108832009/10000000000000:ℚ) (21614100809350,21614100809353)) (right:=powerIntervalFromScaled (21358041171157/2500000000000:ℚ) (22068445281314,22068445281317)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(171/100:ℚ), (171/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(30137523008047/10000000000000:ℚ), (32716082342313/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61/32:ℚ) (30137523008047,30137523008050)) (right:=powerIntervalFromScaled (2:ℚ) (32716082342310,32716082342313)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(36388823113381/10000000000000:ℚ), (38712362196611/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21283912643383/10000000000000:ℚ) (36388823113381,36388823113384)) (right:=powerIntervalFromScaled (22068445281317/10000000000000:ℚ) (38712362196608,38712362196611)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(311399473429/400000000000:ℚ), (4495347684147/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(29/32:ℚ), (1:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (29/32 : ℝ)
  have h46 : (⟨(29/32:ℚ), (29/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(528170487841/625000000000:ℚ), (8450727805459/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/32:ℚ) (8450727805456,8450727805459)) (right:=powerIntervalFromScaled (29/32:ℚ) (8450727805456,8450727805459)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (29/32 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (528170487841/625000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := v2 ^ v36
  have h56 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h2 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h56SignedHi : signedNormPower p (1 : ℝ)=v56 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v56,v36,v2,v50]
  have h56Hi : v56≤(5000000000001/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h56.2
  have h44Lo : (29/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v64 : ℝ := signedNormPower p v44
  have h64 : (⟨(528170487841/625000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h56SignedHi.trans_le h56Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v66 : ℝ := v4 * v64
  have h66 : (⟨(528170487841/312500000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v28 ^ v36
  have h68 : (⟨(37359457857741/10000000000000:ℚ), (38712362196611/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (432282016187/200000000000:ℚ) (37359457857741,37359457857744)) (right:=powerIntervalFromScaled (22068445281317/10000000000000:ℚ) (38712362196608,38712362196611)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v66 / v68
  have h70 : (⟨(109147664027/250000000000:ℚ), (5353396742577/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h68 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v42
  have h72 : (⟨(7788100830459/10000000000000:ℚ), (4497145823221/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v0 * v70
  have h74 : (⟨(545847467799/1250000000000:ℚ), (2677233710963/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h70) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 - v74
  have h76 : (⟨(2433633408533/10000000000000:ℚ), (92550238081/200000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h72 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v30 / v6
  have h78 : (⟨(624954301877/1250000000000:ℚ), (2499817207509/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(-513200201297/2000000000000:ℚ), (-186061255483/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v64,v66,v68,v70,v72,v74,v76,v78,v80,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h80

private theorem cyclicDeficitBound21 (t : ℝ) (htI : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1103422263/2500000000000:ℚ), (4413689061/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) t) := by
  let p : ℝ := (271/100 : ℝ)
  have hpI : (⟨(271/100:ℚ), (271/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(271/100 : ℝ) := by norm_num
  let v0 : ℝ := (5001/5000 : ℝ)
  have h0 : (⟨(5001/5000:ℚ), (5001/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5001/5000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/271:ℚ), (100/271:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1:ℚ), (-1:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(85432164684621/10000000000000:ℚ), (5339510292789/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(11034222640657/5000000000000:ℚ), (22068445281317/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85432164684621/10000000000000:ℚ) (22068445281314,22068445281317)) (right:=powerIntervalFromScaled (5339510292789/625000000000:ℚ) (22068445281314,22068445281317)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9999999999999/5000000000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(65432164684621/10000000000000:ℚ), (4089510292789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85432164684619/10000000000000:ℚ), (21358041171157/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(22068445281313/10000000000000:ℚ), (22068445281317/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85432164684619/10000000000000:ℚ) (22068445281313,22068445281316)) (right:=powerIntervalFromScaled (21358041171157/2500000000000:ℚ) (22068445281314,22068445281317)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(299978064901/200000000000:ℚ), (14998903245053/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(5001/2500:ℚ), (5001/2500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(2501/2500:ℚ), (2501/2500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(11038636329713/5000000000000:ℚ), (2207727265943/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22072858970369/10000000000000:ℚ), (11036429485187/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(1103422263/2500000000000:ℚ), (4413689061/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1103422263/2500000000000:ℚ), (4413689061/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip21 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (61/32 : ℝ)≤t) (hhi : t≤(2 : ℝ)) : cyclicRatio (271/100 : ℝ) t≤(5001/5000 : ℝ) := by
  have hp : 1<(271/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (61/32 : ℝ) (2 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound21 (2 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1103422263/2500000000000 : ℝ)≤cyclicLineDeficit (271/100 : ℝ) (5001/5000 : ℝ) (2 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(61/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound21 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (271/100 : ℝ) (5001/5000 : ℝ) u≤(-186061255483/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem capAt270Cell0 : cyclicConstant (271/100 : ℝ)≤(5001/5000 : ℝ) := by
  refine HlawkaSchatten.DiagonalCutoff4.cyclicConstant_upper_of_ratios
    (p:=(271/100 : ℝ)) (K:=(5001/5000 : ℝ)) (by norm_num) ?_
  intro t ht
  by_cases h0 : t≤(11/16 : ℝ)
  · exact cyclicDerivativeStrip0 t ht (by linarith only [ht.1]) h0
  by_cases h1 : t≤(25/32 : ℝ)
  · exact cyclicDerivativeStrip1 t ht (by linarith only [h0]) h1
  by_cases h2 : t≤(7/8 : ℝ)
  · exact cyclicDerivativeStrip2 t ht (by linarith only [h1]) h2
  by_cases h3 : t≤(59/64 : ℝ)
  · exact cyclicDerivativeStrip3 t ht (by linarith only [h2]) h3
  by_cases h4 : t≤(121/128 : ℝ)
  · exact cyclicDerivativeStrip4 t ht (by linarith only [h3]) h4
  by_cases h5 : t≤(31/32 : ℝ)
  · exact cyclicDerivativeStrip5 t ht (by linarith only [h4]) h5
  by_cases h6 : t≤(251/256 : ℝ)
  · exact cyclicDerivativeStrip6 t ht (by linarith only [h5]) h6
  by_cases h7 : t≤(127/128 : ℝ)
  · exact cyclicDerivativeStrip7 t ht (by linarith only [h6]) h7
  by_cases h8 : t≤(257/256 : ℝ)
  · exact cyclicDerivativeStrip8 t ht (by linarith only [h7]) h8
  by_cases h9 : t≤(65/64 : ℝ)
  · exact cyclicDerivativeStrip9 t ht (by linarith only [h8]) h9
  by_cases h10 : t≤(263/256 : ℝ)
  · exact cyclicDerivativeStrip10 t ht (by linarith only [h9]) h10
  by_cases h11 : t≤(133/128 : ℝ)
  · exact cyclicDerivativeStrip11 t ht (by linarith only [h10]) h11
  by_cases h12 : t≤(17/16 : ℝ)
  · exact cyclicDerivativeStrip12 t ht (by linarith only [h11]) h12
  by_cases h13 : t≤(71/64 : ℝ)
  · exact cyclicDerivativeStrip13 t ht (by linarith only [h12]) h13
  by_cases h14 : t≤(37/32 : ℝ)
  · exact cyclicDerivativeStrip14 t ht (by linarith only [h13]) h14
  by_cases h15 : t≤(5/4 : ℝ)
  · exact cyclicDerivativeStrip15 t ht (by linarith only [h14]) h15
  by_cases h16 : t≤(43/32 : ℝ)
  · exact cyclicDerivativeStrip16 t ht (by linarith only [h15]) h16
  by_cases h17 : t≤(23/16 : ℝ)
  · exact cyclicDerivativeStrip17 t ht (by linarith only [h16]) h17
  by_cases h18 : t≤(13/8 : ℝ)
  · exact cyclicDerivativeStrip18 t ht (by linarith only [h17]) h18
  by_cases h19 : t≤(29/16 : ℝ)
  · exact cyclicDerivativeStrip19 t ht (by linarith only [h18]) h19
  by_cases h20 : t≤(61/32 : ℝ)
  · exact cyclicDerivativeStrip20 t ht (by linarith only [h19]) h20
  exact cyclicDerivativeStrip21 t ht (by linarith only [h20]) ht.2

theorem cyclicConstant_derivative_upper_270_cell0 {q : ℝ} (hq : 1<q) (hU : q≤(271/100 : ℝ)) :
    cyclicConstant q≤(5001/5000 : ℝ) :=
  (HlawkaSchatten.MiddlePrimal.cyclicConstant_monotone_exponent hq hU).trans capAt270Cell0


end HlawkaSchatten.DiagonalConstruction
end

section
open Set HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

/-- The endpoint transport factor uses at most half of the sharp coefficient's excess. -/
theorem activation_transport_le_half_excess {p : ℝ} (ha : Real.log 3/Real.log (3/2)≤p) :
    (3:ℝ)^(1/(Real.log 3/Real.log (3/2))-1/p)≤(cyclicConstant p+1)/2 := by
  let a := Real.log 3/Real.log (3/2)
  let t := (3:ℝ)^(1/p)
  let K := cyclicConstant p
  have alo : 1<a := (by norm_num : (1:ℝ)<5419/2000).trans ordinaryAnchor27095_lt_activation
  have ap : a≤p := ha
  have hp : 1<p := alo.trans_le ap
  have log3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have log32 := Real.log_pos (by norm_num : (1:ℝ)<3/2)
  have root_anchor : (3:ℝ)^(1/a)=3/2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
    have exponent : Real.log 3*(1/a)=Real.log (3/2) := by
      dsimp [a]
      field_simp [log3.ne',log32.ne']
    rw [exponent,Real.exp_log (by norm_num : (0:ℝ)<3/2)]
  have h₁ : 1<t := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr (zero_lt_one.trans hp))
  have gap : 0<3*(t-1) := by linarith only [h₁]
  have t_ne : t-1≠0 := by linarith only [h₁]
  have cyclicAtOne : t/(3*(t-1))≤K := by
    have contact := cyclicRatio_le_constant hp (show (1:ℝ)∈Icc (1/2:ℝ) 2 by constructor <;> norm_num)
    rw [← activationKAtOne_eq hp] at contact
    change (2*t)/(3*(2*t-2))≤K at contact
    rw [show 3*(2*t-2)=2*(3*(t-1)) by ring, mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)] at contact
    exact contact
  have half : (3/2:ℝ)/t≤(t/(3*(t-1))+1)/2 := by
    apply (div_le_iff₀ (zero_lt_one.trans h₁)).2
    have square := sq_nonneg (3/2-t)
    have equivalent : (3/2:ℝ)*(3*(t-1)*2)≤(t+3*(t-1))*t := by
      nlinarith only [square]
    calc
      (3/2:ℝ) ≤ ((t+3*(t-1))*t)/(3*(t-1)*2) :=
        (le_div_iff₀ (by positivity)).2 equivalent
      _ = (t/(3*(t-1))+1)/2*t := by field_simp [t_ne]
  change (3:ℝ)^(1/a-1/p)≤(K+1)/2
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<3),root_anchor]
  exact half.trans (by linarith only [cyclicAtOne])

theorem activationMultiplier_from_threshold {p κ : ℝ} {P : PairSignMatrix}
    {o : Fin 3→Fin 3→Fin 3} {s : Fin 3→Fin 3→Bool}
    (ha : Real.log 3/Real.log (3/2)≤p)
    (ordinary : HasHlawkaConstant (lpNorm (Real.log 3/Real.log (3/2)) : (Fin 3→ℝ)→ℝ) 1)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) :
    2*cyclicConstant p/(cyclicConstant p+1)≤κ := by
  let a := Real.log 3/Real.log (3/2)
  let K := cyclicConstant p
  have alo : 1<a := (by norm_num : (1:ℝ)<5419/2000).trans ordinaryAnchor27095_lt_activation
  have hp := alo.trans_le ha
  have hK : 1≤K := one_le_cyclicConstant hp
  have cap := chart.raw.total_cap
  rw [pairOrbit_total_eq] at cap
  have mass := chart.raw.sum
  rw [Fin.sum_univ_three] at mass
  have cap' : lpNorm p (pairOrbitTotal P)≤1*
      (lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2)) := by
    linarith only [cap,mass]
  have bound := pairOrbitMultiplier_lower_of_ordinary alo.le ha ordinary hK zero_le_one P
    state.mass state.cost cap'
  have denom := activation_transport_le_half_excess ha
  have denom₀ : 0<(3:ℝ)^(1/a-1/p) := by positivity
  have h := div_le_div_of_nonneg_left (zero_le_one.trans hK) denom₀ denom
  have identity : (1+2*(K-1)/(1+1))/(3:ℝ)^(1/a-1/p) = K/(3:ℝ)^(1/a-1/p) := by
    congr 1
    ring
  change (1+2*(K-1)/(1+1))/(3:ℝ)^(1/a-1/p)≤κ at bound
  rw [identity] at bound
  have rearrange : 2*K/(K+1) = K/((K+1)/2) := by
    have h : K+1≠0 := by linarith only [hK]
    field_simp
  rw [rearrange]
  exact h.trans bound

theorem activationStationaryPairFactor_from_threshold {p κ : ℝ} {P : PairSignMatrix}
    {o : Fin 3→Fin 3→Fin 3} {s : Fin 3→Fin 3→Bool}
    (pI : p ∈ Ioc (Real.log 3/Real.log (3/2)) (271/100))
    (ordinary : HasHlawkaConstant (lpNorm (Real.log 3/Real.log (3/2)) : (Fin 3→ℝ)→ℝ) 1)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) :
    (9997/10000:ℝ)≤κ/(2*cyclicConstant p-1) := by
  let K := cyclicConstant p
  have hp := (by norm_num : (1:ℝ)<5419/2000).trans (ordinaryAnchor27095_lt_activation.trans pI.1)
  have hk : 1≤K := one_le_cyclicConstant hp
  have upper : K≤5001/5000 := cyclicConstant_derivative_upper_270_cell0 hp pI.2
  have lower : 2*K/(K+1)≤κ := activationMultiplier_from_threshold pI.1.le ordinary state chart
  have pos : 0<K+1 := by linarith only [hk]
  have excess : 0≤K-1 := sub_nonneg.mpr hk
  have excess_cap : 0≤1/5000-(K-1) := by linarith only [upper]
  have sq : (K-1)^2≤(K-1)/5000 := by nlinarith only [mul_nonneg excess excess_cap]
  have bound : (9997/10000:ℝ)*(2*K-1)≤2*K/(K+1) := by
    apply (le_div_iff₀ pos).2
    nlinarith only [sq,upper]
  exact (le_div_iff₀ (by linarith only [hk] : (0:ℝ)<2*K-1)).2 (bound.trans lower)


end HlawkaSchatten.MiddlePrimal
end

theorem solution {p κ : ℝ} {P : PairSignMatrix}
    {o : Fin 3→Fin 3→Fin 3} {s : Fin 3→Fin 3→Bool}
    (ha : Real.log 3/Real.log (3/2)<p)
    (ordinary : HasHlawkaConstant (lpNorm (Real.log 3/Real.log (3/2)) : (Fin 3→ℝ)→ℝ) 1)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) :
    2*cyclicConstant p/(cyclicConstant p+1)≤κ ∧
      (p≤271/100 → (9997/10000:ℝ)≤κ/(2*cyclicConstant p-1)) := by
  exact ⟨activationMultiplier_from_threshold ha.le ordinary state chart, fun hb =>
    activationStationaryPairFactor_from_threshold ⟨ha,hb⟩ ordinary state chart⟩

#print axioms solution
