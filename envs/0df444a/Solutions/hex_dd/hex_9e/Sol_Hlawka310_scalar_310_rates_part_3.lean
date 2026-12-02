-- Prove2me | solution 1 for Hlawka310.scalar_310_rates_part_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:48:01.385156+00:00
-- url     : https://prove2.me/submissions/1bf9eb61-e079-491f-a839-ad3fa35cf1a6

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry

set_option Elab.async false
open scoped BigOperators
section

open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal









noncomputable def cyclicExponentRateA (p t : ℝ) : ℝ :=
  p * (t ^ p * Real.log t) / (t ^ p + 2) - Real.log (t ^ p + 2)

noncomputable def cyclicExponentRateB (p t : ℝ) : ℝ :=
  p * (2 * (|1-t| ^ p * Real.log |1-t|) + 2 ^ p * Real.log 2) /
    (2 * |1-t| ^ p + 2 ^ p) - Real.log (2 * |1-t| ^ p + 2 ^ p)

noncomputable def normalizedCyclicB (p t : ℝ) : ℝ := cyclicB p t / cyclicA p t

noncomputable def normalizedCyclicC (p t : ℝ) : ℝ := (3:ℝ)^(1/p)*|2-t|/3/cyclicA p t

noncomputable def scaledCyclicExponentRate (p t : ℝ) : ℝ :=
  let b := normalizedCyclicB p t
  let c := normalizedCyclicC p t
  let u := cyclicExponentRateA p t
  let v := cyclicExponentRateB p t
  (c*(Real.log 3+u)*(2-b)+(1-c)*b*(v-u))/(2-b)^2




noncomputable def scaledEnvelopeExponentRate (p q s : ℝ) : ℝ :=
  let M := (1+q^p)/2
  let m := scalarEnvelopeRoot p q
  let rate := (p*(q^p*Real.log q)-s*q^(p-1))/(2*M)-Real.log M
  (s*(1-m)+(1-q)*m*rate)/(2*(1-m)^2)




end HlawkaSchatten.MiddlePrimal
end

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

namespace HlawkaSchatten.Threshold

theorem RatInterval.contains_log_of_witnesses {a out : RatInterval} {x : ℝ}
    (h : a.Contains x) (wLo wHi : LogWitness) (hLo : wLo.Valid a.lo) (hHi : wHi.Valid a.hi)
    (bLo : out.lo ≤ (wLo.bounds.1:ℚ)/logScale)
    (bHi : (wHi.bounds.2:ℚ)/logScale ≤ out.hi) : out.Contains (Real.log x) := by
  have hPos : 0<x := (LogWitness.real_pos hLo).trans_le h.1
  have hlo : (out.lo:ℝ) ≤ (wLo.bounds.1:ℝ)/logScale := by exact_mod_cast bLo
  have hhi : (wHi.bounds.2:ℝ)/logScale ≤ (out.hi:ℝ) := by exact_mod_cast bHi
  exact ⟨hlo.trans ((LogWitness.sound hLo).1.trans (Real.log_le_log (LogWitness.real_pos hLo) h.1)),
    (Real.log_le_log hPos h.2).trans ((LogWitness.sound hHi).2.trans hhi)⟩

end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem lower310RateCell33 (p : ℝ) (ha : (2037/640 : ℝ)≤p) (hb : p≤(1019/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(2037/640:ℚ), (1019/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/1019:ℚ), (640/2037:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(530/63147:ℚ), (270/31589:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(251793434367/10000000000000:ℚ), (51283674697/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1554808325303/2000000000000:ℚ), (7778666565633/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(592097453371/1000000000000:ℚ), (2961248671979/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5920974533710,5922497343958)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5920974533710,5922497343958)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(12341748939/5000000000000:ℚ), (24756325811/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24683497878,24756325811)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24683497878,24756325811)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(90807565590727/10000000000000:ℚ), (45452983658917/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90807565590727,90905967317834)) (right:=powerIntervalFromScaled (2:ℚ) (90807565590727,90905967317834)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(112129170421/250000000000:ℚ), (4495433380171/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1554808325303/2000000000000:ℚ) (4485166816840,4486931761132)) (right:=powerIntervalFromScaled (7778666565633/10000000000000:ℚ) (4493669267658,4495433380171)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(2592097453371/1000000000000:ℚ), (12961248671979/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(12341748939/2500000000000:ℚ), (24756325811/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(90856932586483/10000000000000:ℚ), (5684717498091/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(362129170421/250000000000:ℚ), (14495433380171/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(362129170421/500000000000:ℚ), (3623858345043/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6743266479649/5000000000000:ℚ), (13488762389133/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2592097453371/1000000000000:ℚ) (13486532959298,13488513423873)) (right:=powerIntervalFromScaled (12961248671979/5000000000000:ℚ) (13486781765858,13488762389133)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9998305788731/5000000000000:ℚ), (500255743667/250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90856932586483/10000000000000:ℚ) (19996611577462,20003415487208)) (right:=powerIntervalFromScaled (5684717498091/625000000000:ℚ) (20003420176117,20010229746680)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9036084560447/10000000000000:ℚ), (4519272400109/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (362129170421/500000000000:ℚ) (9036084560447,9036533977772)) (right:=powerIntervalFromScaled (3623858345043/5000000000000:ℚ) (9038096270097,9038544800218)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(3706161284591/2500000000000:ℚ), (7418596687181/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7059956058117/5000000000000:ℚ), (14122303768249/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14119912116234,14122303768249)) (right:=powerIntervalFromScaled (3:ℚ) (14119912116234,14122303768249)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(508206524371/312500000000:ℚ), (16265363365081/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(542086959329/1000000000000:ℚ), (5421787788361/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009402136721/5000000000000:ℚ), (502518679627/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2581403312819/5000000000000:ℚ), (1293838715409/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(480727599891/5000000000000:ℚ), (963915439553/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-974723874439/10000000000000:ℚ), (-974473250517/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3103886337667/10000000000000:ℚ), (-3101565642661/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1197441991863/10000000000000:ℚ), (-1196476404841/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(595292109709/625000000000:ℚ), (4762630609977/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨2592097453371, 2000000000000, 1⟩ ⟨12961248671979, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10722703211817/10000000000000:ℚ), (-2144230032037/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-46678568463/10000000000000:ℚ), (-11635312469/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-46678568463/5000000000000:ℚ), (-11635312469/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(49174225049/7812500000:ℚ), (63011214942437/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(31424825462897/5000000000000:ℚ), (12583626488537/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(200038654587253/10000000000000:ℚ), (25044365999647/1250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(1099651470447/500000000000:ℚ), (22051694052787/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(22067010069883/10000000000000:ℚ), (11038925313527/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨90856932586483, 80000000000000, 3⟩ ⟨5684717498091, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-42410609057/5000000000000:ℚ), (-1914502137/1250000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(16463729679/625000000000:ℚ), (264972726497/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(21172642301/2000000000000:ℚ), (53261497863/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(3415945561/625000000000:ℚ), (55129430381/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(747481320373/1250000000000:ℚ), (2990597863279/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(2216229064417/2500000000000:ℚ), (1774883152097/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10636328942071/10000000000000:ℚ), (10707387194721/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4714508268023/5000000000000:ℚ), (1900436113489/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4741835832511/5000000000000:ℚ), (4778654998913/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2665457225373/10000000000000:ℚ), (1339214897193/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8851894946901/2500000000000:ℚ), (1434246988749/400000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2517949059971/10000000000000:ℚ), (-628000405213/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1554808325303, 1000000000000, -1⟩ ⟨7778666565633, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1131927225377/10000000000000:ℚ), (-1126674631369/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-360448075831/1000000000000:ℚ), (-1792997050077/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(1397/640:ℚ), (699/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5769414459453/10000000000000:ℚ), (5779182514433/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1554808325303/2000000000000:ℚ) (5769414459453,5771684764110)) (right:=powerIntervalFromScaled (7778666565633/10000000000000:ℚ) (5776914628931,5779182514433)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17308243378359/10000000000000:ℚ), (17337547543299/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-20942028301609/10000000000000:ℚ), (-20894237478513/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(362129170421/250000000000:ℚ), (3623858345043/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7228783957553/5000000000000:ℚ), (-14414358598683/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3226071258757/10000000000000:ℚ), (-3218986130297/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨362129170421, 250000000000, -1⟩ ⟨3623858345043, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11238581784809/10000000000000:ℚ), (-5594143669963/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1442182799673/5000000000000:ℚ), (2891746318659/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2221333434367/10000000000000:ℚ), (445191674697/2000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(501803918747/2500000000000:ℚ), (2011942448217/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1130568987531/5000000000000:ℚ), (-140358160781/625000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(155806906071/2500000000000:ℚ), (646015746163/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(46219805059/5000000000000:ℚ), (92913297461/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(46219805059/2500000000000:ℚ), (92913297461/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(33538128627153/10000000000000:ℚ), (3494258280289/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1554808325303/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7418596687181/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4519272400109/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8851894946901/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(3494258280289/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1554808325303/2000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7418596687181/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4519272400109/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8851894946901/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (3494258280289/1000000000000 : ℝ)≤(8851894946901/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell34 (p : ℝ) (ha : (1019/320 : ℝ)≤p) (hb : p≤(2039/640 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1019/320:ℚ), (2039/640:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(640/2039:ℚ), (320/1019:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(270/31589:ℚ), (550/63209:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(64104593371/2500000000000:ℚ), (65259694031/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1942355305969/2500000000000:ℚ), (1943510406629/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(2959726057507/5000000000000:ℚ), (5920974533713/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5919452115014,5920974533713)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5919452115014,5920974533713)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(769090131/312500000000:ℚ), (24683497881/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24610884192,24683497881)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24610884192,24683497881)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(90905967317831/10000000000000:ℚ), (1137555945949/125000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (90905967317831,91004475675920)) (right:=powerIntervalFromScaled (2:ℚ) (90905967317831,91004475675920)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4474918661543/10000000000000:ℚ), (897033363369/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1942355305969/2500000000000:ℚ) (4474918661543,4476683731629)) (right:=powerIntervalFromScaled (1943510406629/2500000000000:ℚ) (4483402566799,4485166816845)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(12959726057507/5000000000000:ℚ), (25920974533713/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(769090131/156250000000:ℚ), (24683497881/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(18191037817243/2000000000000:ℚ), (45526921335841/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14474918661543/10000000000000:ℚ), (2897033363369/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7237459330771/10000000000000:ℚ), (7242583408423/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13484306133523/10000000000000:ℚ), (6743266479651/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12959726057507/5000000000000:ℚ) (13484306133523,13486284206692)) (right:=powerIntervalFromScaled (25920974533713/10000000000000:ℚ) (13484554727667,13486532959302)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9998299762961/5000000000000:ℚ), (20010210971033/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18191037817243/2000000000000:ℚ) (19996599525922,20003400086563)) (right:=powerIntervalFromScaled (45526921335841/5000000000000:ℚ) (20003404755155,20010210971033)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9034525785497/10000000000000:ℚ), (9036982976593/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7237459330771/10000000000000:ℚ) (9034525785497,9034975669369)) (right:=powerIntervalFromScaled (7242583408423/10000000000000:ℚ) (9036533977770,9036982976593)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(3706771708167/2500000000000:ℚ), (14839629694617/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(2823504642913/2000000000000:ℚ), (14119912116237/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14117523214565,14119912116237)) (right:=powerIntervalFromScaled (3:ℚ) (14117523214565,14119912116237)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(130078858899/80000000000:ℚ), (4065652194969/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(43359619633/80000000000:ℚ), (1355217398323/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(401878857263/1000000000000:ℚ), (4020132396591/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5160370305383/10000000000000:ℚ), (1293228291833/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(963017023407/10000000000000:ℚ), (965474214503/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-974473250519/10000000000000:ℚ), (-487111345519/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-388076358947/1250000000000:ℚ), (-1551145190887/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1197791858331/10000000000000:ℚ), (-1196826291287/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1904817281457/2000000000000:ℚ), (4762336877673/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨12959726057507, 10000000000000, 1⟩ ⟨25920974533713, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10722465613677/10000000000000:ℚ), (-2680228174643/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-23270624941/5000000000000:ℚ), (-46404335257/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-23270624941/2500000000000:ℚ), (-46404335257/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(7876401867803/1250000000000:ℚ), (31539747866553/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(3145906622133/500000000000:ℚ), (984166985353/156250000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(40070985599419/2000000000000:ℚ), (200671648313477/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(1100200288743/500000000000:ℚ), (5515673441217/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(5519454661541/2500000000000:ℚ), (11044329581307/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨18191037817243, 16000000000000, 3⟩ ⟨45526921335841, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-42326693877/5000000000000:ℚ), (-945305081/625000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(65914318251/2500000000000:ℚ), (26521018811/1000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(105958283583/10000000000000:ℚ), (106618006913/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(54678398021/10000000000000:ℚ), (1723517787/312500000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979867603409/10000000000000:ℚ), (598121142737/1000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(221660040509/250000000000:ℚ), (8875896270739/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5318129655409/5000000000000:ℚ), (10707340732381/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(23576336697/25000000000:ℚ), (1187965570951/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9485213076821/10000000000000:ℚ), (1194859642099/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2662942168867/10000000000000:ℚ), (668975765919/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(35446773859553/10000000000000:ℚ), (35895924622573/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1261947099753/5000000000000:ℚ), (-2517949059969/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1942355305969, 1250000000000, -1⟩ ⟨1943510406629, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-566004325643/5000000000000:ℚ), (-563380861863/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3606508812457/10000000000000:ℚ), (-3588031863989/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(699/320:ℚ), (1399/640:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(179989222033/312500000000:ℚ), (2884707229729/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1942355305969/2500000000000:ℚ) (5759655105056,5761926921752)) (right:=powerIntervalFromScaled (1943510406629/2500000000000:ℚ) (5767145047831,5769414459458)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(539967666099/312500000000:ℚ), (8654121689187/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-20914752190831/10000000000000:ℚ), (-20866997179157/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7237459330771/5000000000000:ℚ), (7242583408423/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7224480040223/5000000000000:ℚ), (-14405769324581/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3233148693479/10000000000000:ℚ), (-25203681709/78125000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7237459330771, 5000000000000, -1⟩ ⟨7242583408423, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-5611444410847/5000000000000:ℚ), (-5586310315551/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2889051070221/10000000000000:ℚ), (2896422643509/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(556489593371/2500000000000:ℚ), (557644694031/2500000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(502761958067/2500000000000:ℚ), (2015770242779/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2262276532479/10000000000000:ℚ), (-2246867450093/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(313387268871/5000000000000:ℚ), (81194399177/1250000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(92740178737/10000000000000:ℚ), (1456469467/156250000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(92740178737/5000000000000:ℚ), (1456469467/78125000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(33620176646719/10000000000000:ℚ), (8755040186763/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1942355305969/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14839629694617/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9036982976593/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (35446773859553/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(8755040186763/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1942355305969/2500000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14839629694617/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9036982976593/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(35446773859553/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (8755040186763/2500000000000 : ℝ)≤(35446773859553/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell35 (p : ℝ) (ha : (2039/640 : ℝ)≤p) (hb : p≤(51/16 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(2039/640:ℚ), (51/16:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(16/51:ℚ), (640/2039:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(550/63209:ℚ), (14/1581:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(261038776123/10000000000000:ℚ), (265654648957/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7764805351043/10000000000000:ℚ), (7769421223877/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5917930087767/10000000000000:ℚ), (5919452115017/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5917930087767,5919452115017)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5917930087767,5919452115017)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(613462103/250000000000:ℚ), (4922176839/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24538484120,24610884195)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24538484120,24610884195)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(91004475675917/10000000000000:ℚ), (91103090780537/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (91004475675917,91103090780537)) (right:=powerIntervalFromScaled (2:ℚ) (91004475675917,91103090780537)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4464688896683/10000000000000:ℚ), (4474918661547/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7764805351043/10000000000000:ℚ) (4464688896683,4466454079188)) (right:=powerIntervalFromScaled (7769421223877/10000000000000:ℚ) (4473154287394,4474918661547)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25917930087767/10000000000000:ℚ), (25919452115017/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(613462103/125000000000:ℚ), (4922176839/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(91053552644157/10000000000000:ℚ), (91152312548927/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14464688896683/10000000000000:ℚ), (14474918661547/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7232344448341/10000000000000:ℚ), (3618729665387/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6741040953671/5000000000000:ℚ), (13484306133527/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25917930087767/10000000000000:ℚ) (13482081907342,13484057593287)) (right:=powerIntervalFromScaled (25919452115017/10000000000000:ℚ) (13482330289348,13484306133527)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19996587541289/10000000000000:ℚ), (20010192269071/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91053552644157/10000000000000:ℚ) (19996587541289,20003384756167)) (right:=powerIntervalFromScaled (91152312548927/10000000000000:ℚ) (20003389404529,20010192269071)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(451648549579/500000000000:ℚ), (4517712567273/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7232344448341/10000000000000:ℚ) (9032970991580,9033421339657)) (right:=powerIntervalFromScaled (3618729665387/5000000000000:ℚ) (9034975669367,9035425134546)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(926845407509/625000000000:ℚ), (14842064012513/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7057568529267/5000000000000:ℚ), (1764690401821/1250000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14115137058534,14117523214568)) (right:=powerIntervalFromScaled (3:ℚ) (14115137058534,14117523214568)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8128554553583/5000000000000:ℚ), (16259857362379/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1083807273811/2000000000000:ℚ), (5419952454127/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018772872251/10000000000000:ℚ), (160804614343/400000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5157935987487/10000000000000:ℚ), (323154592491/625000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(482287432727/5000000000000:ℚ), (48351450421/500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-6088891819/62500000000:ℚ), (-973972195983/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-310533482769/1000000000000:ℚ), (-3103014543139/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1198141524873/10000000000000:ℚ), (-1197175977859/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9523499175761/10000000000000:ℚ), (1190510800911/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25917930087767, 20000000000000, 1⟩ ⟨25919452115017, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10722227932161/10000000000000:ℚ), (-536033757681/500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-1450135477/312500000000:ℚ), (-11566955853/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-1450135477/156250000000:ℚ), (-11566955853/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(63079495733093/10000000000000:ℚ), (63147850514831/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(12597337412513/2000000000000:ℚ), (63055314868007/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(20067164831339/1000000000000:ℚ), (200988816141773/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(11007490797651/5000000000000:ℚ), (22073692931813/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(5522156827563/2500000000000:ℚ), (690608368317/312500000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨91053552644157, 80000000000000, 3⟩ ⟨91152312548927, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-42243095421/5000000000000:ℚ), (-14934378439/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(6597373863/250000000000:ℚ), (132723866531/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(53026694217/5000000000000:ℚ), (106713050859/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(54701658879/10000000000000:ℚ), (55175699943/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(239195385657/400000000000:ℚ), (5981227127749/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8867885787741/10000000000000:ℚ), (8877375590343/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5318094481389/5000000000000:ℚ), (5353646776861/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4716025446937/5000000000000:ℚ), (1901053328649/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9486752552753/10000000000000:ℚ), (2390110585797/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2660430365101/10000000000000:ℚ), (267337960059/1000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(3548599140451/1000000000000:ℚ), (898392462043/250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-632459260461/2500000000000:ℚ), (-157743387469/625000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7764805351043, 5000000000000, -1⟩ ⟨7769421223877, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1132081498923/10000000000000:ℚ), (-281710060223/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1804254888909/5000000000000:ℚ), (-1795021289983/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(1399/640:ℚ), (35/16:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5749904466161/10000000000000:ℚ), (5759655105061/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7764805351043/10000000000000:ℚ) (5749904466161,5752177778144)) (right:=powerIntervalFromScaled (7769421223877/10000000000000:ℚ) (5757384184098,5759655105061)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17249713398483/10000000000000:ℚ), (17278965315183/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-20887475093001/10000000000000:ℚ), (-20839755978449/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7232344448341/5000000000000:ℚ), (3618729665387/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-3610080251673/2500000000000:ℚ), (-14397148934459/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3240218426727/10000000000000:ℚ), (-1616574346737/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7232344448341, 5000000000000, -1⟩ ⟨3618729665387, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-5603586156609/5000000000000:ℚ), (-2789232626933/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1446862298181/5000000000000:ℚ), (145054351263/500000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2230578776123/10000000000000:ℚ), (2235194648957/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(402975067583/2000000000000:ℚ), (2019593391179/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1131696556879/5000000000000:ℚ), (-1123991206343/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(157582870651/2500000000000:ℚ), (326552306287/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(46520233553/5000000000000:ℚ), (93514510313/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(46520233553/2500000000000:ℚ), (93514510313/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(33702335631883/10000000000000:ℚ), (35097879067499/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7764805351043/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14842064012513/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4517712567273/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (3548599140451/1000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(35097879067499/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7764805351043/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14842064012513/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4517712567273/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(3548599140451/1000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (35097879067499/10000000000000 : ℝ)≤(3548599140451/1000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell36 (p : ℝ) (ha : (51/16 : ℝ)≤p) (hb : p≤(2041/640 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(51/16:ℚ), (2041/640:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(640/2041:ℚ), (16/51:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(14/1581:ℚ), (570/63271:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(66413662239/2500000000000:ℚ), (270265998641/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7760194001359/10000000000000:ℚ), (1941201337761/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1479102112967/2500000000000:ℚ), (591793008777/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5916408451868,5917930087770)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5916408451868,5917930087770)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(4893259407/2000000000000:ℚ), (24538484123/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24466297035,24538484123)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24466297035,24538484123)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(45551545390267/5000000000000:ℚ), (45600906373679/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (91103090780534,91201812747358)) (right:=powerIntervalFromScaled (2:ℚ) (91103090780534,91201812747358)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2227238752321/5000000000000:ℚ), (279043056043/625000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7760194001359/10000000000000:ℚ) (4454477504642,4456242786248)) (right:=powerIntervalFromScaled (1941201337761/2500000000000:ℚ) (4462924411798,4464688896688)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(6479102112967/2500000000000:ℚ), (2591793008777/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(4893259407/1000000000000:ℚ), (24538484123/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(22788005843651/2500000000000:ℚ), (22812722428901/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7227238752321/5000000000000:ℚ), (904043056043/625000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7227238752321/10000000000000:ℚ), (904043056043/1250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13479860276303/10000000000000:ℚ), (2696416381469/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6479102112967/2500000000000:ℚ) (13479860276303,13481833579197)) (right:=powerIntervalFromScaled (2591793008777/1000000000000:ℚ) (13480108446450,13482081907345)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(3999315124649/2000000000000:ℚ), (10005086820233/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22788005843651/2500000000000:ℚ) (19996575623245,20003369495695)) (right:=powerIntervalFromScaled (22812722428901/2500000000000:ℚ) (20003374123915,20010173640466)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(564463760841/625000000000:ℚ), (180677425377/200000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7227238752321/10000000000000:ℚ) (9031420173456,9031870983402)) (right:=powerIntervalFromScaled (904043056043/1250000000000:ℚ) (9033421339655,9033871268850)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7415982101529/5000000000000:ℚ), (1484449633031/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14112753643443/10000000000000:ℚ), (14115137058537/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14112753643443,14115137058537)) (right:=powerIntervalFromScaled (3:ℚ) (14112753643443,14115137058537)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(3250872801767/2000000000000:ℚ), (1625710910717/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2709060668139/5000000000000:ℚ), (5419036369057/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018757172307/10000000000000:ℚ), (2010049161483/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(515550366969/1000000000000:ℚ), (2584017898471/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(19322574623/200000000000:ℚ), (60536239159/625000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-194794439197/2000000000000:ℚ), (-973721765337/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3106058206259/10000000000000:ℚ), (-3103738127011/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1198490991539/10000000000000:ℚ), (-119752546461/1000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1904582412151/2000000000000:ℚ), (2380874793941/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨6479102112967, 5000000000000, 1⟩ ⟨2591793008777, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10721990167303/10000000000000:ℚ), (-2144087505073/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-23133911709/5000000000000:ℚ), (-23065856579/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-23133911709/2500000000000:ℚ), (-23065856579/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(63147850514819/10000000000000:ℚ), (63216279367793/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(63055314867983/10000000000000:ℚ), (63124015941477/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(40197763228339/2000000000000:ℚ), (201306432088367/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(22025956872103/10000000000000:ℚ), (4416938311091/2000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(11049718030897/5000000000000:ℚ), (22110276497291/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨22788005843651, 20000000000000, 3⟩ ⟨22812722428901, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-21079906297/2500000000000:ℚ), (-14744506339/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(132066359689/5000000000000:ℚ), (265685361317/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(26537131511/2500000000000:ℚ), (106808127547/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(10944982311/2000000000000:ℚ), (55198822657/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(2989950838517/5000000000000:ℚ), (5981242827693/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8869368761157/10000000000000:ℚ), (8878853720639/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10636117900177/10000000000000:ℚ), (2676811415241/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9433565184381/10000000000000:ℚ), (1901361359493/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(148254532749/156250000000:ℚ), (4781002810061/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1328960904409/5000000000000:ℚ), (333857424981/1250000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(3552523242697/1000000000000:ℚ), (35975496300903/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2535777589363/10000000000000:ℚ), (-1264918520921/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7760194001359, 5000000000000, -1⟩ ⟨1941201337761, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-113214580477/1000000000000:ℚ), (-1126910219329/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-144419349221/400000000000:ℚ), (-3592026324111/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(35/16:ℚ), (1401/640:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(2870081278807/5000000000000:ℚ), (2874952233083/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7760194001359/10000000000000:ℚ) (5740162557614,5742437348174)) (right:=powerIntervalFromScaled (1941201337761/2500000000000:ℚ) (5747632052616,5749904466166)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(8610243836421/5000000000000:ℚ), (8624856699249/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-20860197129023/10000000000000:ℚ), (-20812513996953/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7227238752321/5000000000000:ℚ), (904043056043/625000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14431650761727/10000000000000:ℚ), (-7194248747969/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3247280450799/10000000000000:ℚ), (-1620109213361/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7227238752321, 5000000000000, -1⟩ ⟨904043056043, 625000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-2238286467001/2000000000000:ℚ), (-11141217045139/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(57967723869/200000000000:ℚ), (181608717477/625000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(558798662239/2500000000000:ℚ), (2239805998641/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1009349102209/5000000000000:ℚ), (2023411905893/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-452897548613/2000000000000:ℚ), (-449815096881/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(126779690077/2000000000000:ℚ), (656663995227/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(18668094503/2000000000000:ℚ), (93814688039/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(18668094503/1000000000000:ℚ), (93814688039/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(16892302890819/5000000000000:ℚ), (4396967210027/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7760194001359/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(1484449633031/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(180677425377/200000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (3552523242697/1000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(4396967210027/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7760194001359/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1484449633031/1000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (180677425377/200000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(3552523242697/1000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (4396967210027/1250000000000 : ℝ)≤(3552523242697/1000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell37 (p : ℝ) (ha : (2041/640 : ℝ)≤p) (hb : p≤(1021/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(2041/640:ℚ), (1021/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/1021:ℚ), (640/2041:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(570/63271:ℚ), (290/31651:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(3378324983/125000000000:ℚ), (274872831823/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7755587168177/10000000000000:ℚ), (97002425017/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(369680450451/625000000000:ℚ), (5916408451871/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5914887207216,5916408451871)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5914887207216,5916408451871)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(6098580577/2500000000000:ℚ), (12233148519/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24394322308,24466297038)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24394322308,24466297038)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(18240362549471/2000000000000:ℚ), (45650320846091/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (91201812747355,91300641692182)) (right:=powerIntervalFromScaled (2:ℚ) (91201812747355,91300641692182)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4444284467761/10000000000000:ℚ), (4454477504647/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7755587168177/10000000000000:ℚ) (4444284467761,4446049835207)) (right:=powerIntervalFromScaled (97002425017/125000000000:ℚ) (4452712922333,4454477504647)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(1619680450451/625000000000:ℚ), (25916408451871/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(6098580577/1250000000000:ℚ), (12233148519/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(91250601391971/10000000000000:ℚ), (45674787143129/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14444284467761/10000000000000:ℚ), (14454477504647/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(180553555847/250000000000:ℚ), (1806809688081/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13477641235963/10000000000000:ℚ), (6739930138153/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1619680450451/625000000000:ℚ) (13477641235963,13479612159970)) (right:=powerIntervalFromScaled (25916408451871/10000000000000:ℚ) (13477889194530,13479860276306)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19996563771469/10000000000000:ℚ), (20010155084887/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91250601391971/10000000000000:ℚ) (19996563771469,20003354304823)) (right:=powerIntervalFromScaled (45674787143129/5000000000000:ℚ) (20003358912989,20010155084887)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(1805974665177/2000000000000:ℚ), (4516160687139/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (180553555847/250000000000:ℚ) (9029873325885,9030324595372)) (right:=powerIntervalFromScaled (1806809688081/2500000000000:ℚ) (9031870983400,9032321374278)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14834399883667/10000000000000:ℚ), (14846926650261/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(2822074592921/2000000000000:ℚ), (7056376821723/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14110372964605,14112753643446)) (right:=powerIntervalFromScaled (3:ℚ) (14110372964605,14112753643446)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16251622061983/10000000000000:ℚ), (16254364008839/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2708603676997/5000000000000:ℚ), (135453033407/250000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018741472799/10000000000000:ℚ), (4020081289761/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5153073349739/10000000000000:ℚ), (5165600116333/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(483839312861/5000000000000:ℚ), (194025334823/2000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-973721765339/10000000000000:ℚ), (-973471399081/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-621356201507/2000000000000:ℚ), (-3104461133631/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1198840258379/10000000000000:ℚ), (-598937375793/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9522325062251/10000000000000:ℚ), (9522912060757/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨1619680450451, 1250000000000, 1⟩ ⟨25916408451871, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-335054759973/312500000000:ℚ), (-10720199813837/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-9226342633/2000000000000:ℚ), (-45996003309/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-9226342633/1000000000000:ℚ), (-45996003309/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(63216279367781/10000000000000:ℚ), (12656956474451/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(63124015941451/10000000000000:ℚ), (63192790365637/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(201306432088283/10000000000000:ℚ), (201624496760361/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(22036931607087/10000000000000:ℚ), (176765517101/80000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(22110244900437/10000000000000:ℚ), (11060542647851/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨91250601391971, 80000000000000, 3⟩ ⟨45674787143129, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-16830737723/2000000000000:ℚ), (-3638815703/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(52874113509/2000000000000:ℚ), (53184614569/2000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(53121848199/5000000000000:ℚ), (53451618483/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(3421759753/625000000000:ℚ), (55221937331/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979918710239/10000000000000:ℚ), (5981258527201/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(177417010839/200000000000:ℚ), (8880330662961/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5318023062611/5000000000000:ℚ), (2676799264081/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9435077553413/10000000000000:ℚ), (2377086258341/2500000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9489825709461/10000000000000:ℚ), (1912713394139/2000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2655416494779/10000000000000:ℚ), (1334171228093/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(4445562116409/1250000000000:ℚ), (9003829521187/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2541715844443/10000000000000:ℚ), (-2535777589361/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7755587168177, 5000000000000, -1⟩ ⟨97002425017, 62500000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-283050401307/2500000000000:ℚ), (-1126971695409/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3612430746681/10000000000000:ℚ), (-359398317239/1000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(1401/640:ℚ), (701/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(22384489821/39062500000:ℚ), (5740162557619/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7755587168177/10000000000000:ℚ) (5730429394176,5732705646646)) (right:=powerIntervalFromScaled (97002425017/125000000000:ℚ) (5737888668187,5740162557619)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(67153469463/39062500000:ℚ), (17220487672857/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-10416459209769/5000000000000:ℚ), (-10392635677459/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(180553555847/125000000000:ℚ), (1806809688081/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7211474706843/5000000000000:ℚ), (-14379815076839/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3254334758049/10000000000000:ℚ), (-1623640225397/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨180553555847, 125000000000, -1⟩ ⟨1806809688081, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-2793917240723/2500000000000:ℚ), (-1112548031879/1000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1451517938583/5000000000000:ℚ), (582076004469/2000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(27997574983/125000000000:ℚ), (2244412831823/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(2022516444227/10000000000000:ℚ), (1013612899679/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1132780222333/5000000000000:ℚ), (-2250146689467/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(254990173/4000000000:ℚ), (330116666439/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(93640192267/10000000000000:ℚ), (94114576383/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(93640192267/5000000000000:ℚ), (94114576383/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(1693349364677/500000000000:ℚ), (35253736504271/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7755587168177/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14846926650261/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4516160687139/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (4445562116409/1250000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(35253736504271/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7755587168177/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14846926650261/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4516160687139/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(4445562116409/1250000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (35253736504271/10000000000000 : ℝ)≤(4445562116409/1250000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell38 (p : ℝ) (ha : (1021/320 : ℝ)≤p) (hb : p≤(2043/640 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1021/320:ℚ), (2043/640:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(640/2043:ℚ), (320/1021:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(290/31651:ℚ), (590/63333:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(137436415911/5000000000000:ℚ), (279475155133/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7750984844867/10000000000000:ℚ), (3877793584089/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(369585397107/625000000000:ℚ), (5914887207219/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5913366353712,5914887207219)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5913366353712,5914887207219)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(6080639829/2500000000000:ℚ), (24394322311/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24322559316,24394322311)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24322559316,24394322311)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(91300641692179/10000000000000:ℚ), (91399577730933/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (91300641692179,91399577730933)) (right:=powerIntervalFromScaled (2:ℚ) (91300641692179,91399577730933)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4434109768357/10000000000000:ℚ), (2222142233883/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7750984844867/10000000000000:ℚ) (4434109768357,4435875208437)) (right:=powerIntervalFromScaled (3877793584089/5000000000000:ℚ) (4442519801285,4444284467766)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(1619585397107/625000000000:ℚ), (25914887207219/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(6080639829/1250000000000:ℚ), (24394322311/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(91349286810811/10000000000000:ℚ), (18289673275111/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14434109768357/10000000000000:ℚ), (7222142233883/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3608527442089/5000000000000:ℚ), (7222142233883/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13475424781891/10000000000000:ℚ), (6738820617983/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1619585397107/625000000000:ℚ) (13475424781891,13477393331165)) (right:=powerIntervalFromScaled (25914887207219/10000000000000:ℚ) (13475672529156,13477641235966)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9998275992823/5000000000000:ℚ), (2501267075251/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91349286810811/10000000000000:ℚ) (19996551985646,20003339183229)) (right:=powerIntervalFromScaled (18289673275111/2000000000000:ℚ) (20003343771428,20010136602008)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(564270652727/625000000000:ℚ), (2257693861401/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3608527442089/5000000000000:ℚ) (9028330443632,9028782170336)) (right:=powerIntervalFromScaled (7222142233883/10000000000000:ℚ) (9030324595370,9030775445604)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(1854604195529/1250000000000:ℚ), (742467748731/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7053997508673/5000000000000:ℚ), (55118644393/39062500000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14107995017346,14110372964608)) (right:=powerIntervalFromScaled (3:ℚ) (14107995017346,14110372964608)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(4062220815307/2500000000000:ℚ), (4062905515497/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5416294420409/10000000000000:ℚ), (1354301838499/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(1004681443433/2500000000000:ℚ), (4020064258959/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(257532251269/500000000000:ℚ), (645395804471/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(242306138599/2500000000000:ℚ), (60729347273/625000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-973471399083/10000000000000:ℚ), (-973221097201/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3107503231761/10000000000000:ℚ), (-388147945407/1250000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1199189325441/10000000000000:ℚ), (-29955595971/250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1190217272529/1250000000000:ℚ), (9522325062253/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨1619585397107, 1250000000000, 1⟩ ⟨25914887207219, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5360757193847/5000000000000:ℚ), (-41874851637/39062500000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-11499000829/2500000000000:ℚ), (-11465173173/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-11499000829/1250000000000:ℚ), (-11465173173/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(63284782372243/10000000000000:ℚ), (63353359608571/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(63192790365611/10000000000000:ℚ), (63261638223187/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(201624496760277/10000000000000:ℚ), (10097150538279/500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(5511976450521/2500000000000:ℚ), (1381667948759/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(11060526912917/5000000000000:ℚ), (22131894181027/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨91349286810811, 80000000000000, 3⟩ ⟨18289673275111, 16000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-83988378943/10000000000000:ℚ), (-1436664569/1000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(264608498987/10000000000000:ℚ), (26616086761/1000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(53169449741/5000000000000:ℚ), (53499189551/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(27385696181/5000000000000:ℚ), (55245043967/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979935741041/10000000000000:ℚ), (1495318556567/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4436165565731/5000000000000:ℚ), (111022580233/125000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10635973640129/10000000000000:ℚ), (2676786935501/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1179573500509/1250000000000:ℚ), (4754940677013/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4745679698217/5000000000000:ℚ), (9565126397993/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2652914417747/10000000000000:ℚ), (533165752869/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(17801892460947/5000000000000:ℚ), (36055163837951/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1273825904727/5000000000000:ℚ), (-2541715844441/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7750984844867, 5000000000000, -1⟩ ⟨3877793584089, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-283062234151/2500000000000:ℚ), (-563512352711/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-903587725579/2500000000000:ℚ), (-3595913200737/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(701/320:ℚ), (1403/640:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5720704990533/10000000000000:ℚ), (5730429394181/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7750984844867/10000000000000:ℚ) (5720704990533,5722982688289)) (right:=powerIntervalFromScaled (3877793584089/5000000000000:ℚ) (5728154045529,5730429394181)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17162114971599/10000000000000:ℚ), (17191288182543/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-20805639084859/10000000000000:ℚ), (-1297376760771/625000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3608527442089/2500000000000:ℚ), (7222142233883/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7207108515439/5000000000000:ℚ), (-14371101745233/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3261381340863/10000000000000:ℚ), (-813583689511/2500000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3608527442089, 2500000000000, -1⟩ ⟨7222142233883, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-5579941136417/5000000000000:ℚ), (-1110972040437/1000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(726918415797/2500000000000:ℚ), (182188041819/625000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1122206415911/5000000000000:ℚ), (2249015155133/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(2026330069761/10000000000000:ℚ), (2031035083977/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1133305621459/5000000000000:ℚ), (-2251196052201/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(64106242027/1000000000000:ℚ), (663812616903/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(23484905921/2500000000000:ℚ), (47207086339/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(23484905921/1250000000000:ℚ), (47207086339/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(3394948036331/1000000000000:ℚ), (35331875457367/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7750984844867/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(742467748731/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2257693861401/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (17801892460947/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(35331875457367/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7750984844867/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (742467748731/500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2257693861401/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(17801892460947/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (35331875457367/10000000000000 : ℝ)≤(17801892460947/5000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell39 (p : ℝ) (ha : (2043/640 : ℝ)≤p) (hb : p≤(511/160 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(2043/640:ℚ), (511/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/511:ℚ), (640/2043:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(590/63333:ℚ), (150/15841:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(69868788783/2500000000000:ℚ), (284072975191/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7746387024809/10000000000000:ℚ), (1937746211217/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(2955922945627/5000000000000:ℚ), (1182673270743/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5911845891254,5913366353715)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5911845891254,5913366353715)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(6062751859/2500000000000:ℚ), (24322559319/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24251007436,24322559319)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24251007436,24322559319)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(9139957773093/1000000000000:ℚ), (91498620979663/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (91399577730930,91498620979663)) (right:=powerIntervalFromScaled (2:ℚ) (91399577730930,91498620979663)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4423953388707/10000000000000:ℚ), (2217054884181/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7746387024809/10000000000000:ℚ) (4423953388707,4425718888272)) (right:=powerIntervalFromScaled (1937746211217/2500000000000:ℚ) (4432345030913,4434109768362)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(12955922945627/5000000000000:ℚ), (5182673270743/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(6062751859/1250000000000:ℚ), (24322559319/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(45724039872901/5000000000000:ℚ), (91547266098301/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14423953388707/10000000000000:ℚ), (7217054884181/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7211976694353/10000000000000:ℚ), (7217054884181/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6736605454833/5000000000000:ℚ), (2695084956379/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12955922945627/5000000000000:ℚ) (13473210909666,13475177088350)) (right:=powerIntervalFromScaled (5182673270743/2000000000000:ℚ) (13473458445905,13475424781895)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9998270132731/5000000000000:ℚ), (20010118191503/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45724039872901/5000000000000:ℚ) (19996540265462,20003324130594)) (right:=powerIntervalFromScaled (91547266098301/10000000000000:ℚ) (20003328698913,20010118191503)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9026791521459/10000000000000:ℚ), (1805846695521/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7211976694353/10000000000000:ℚ) (9026791521459,9027243703066)) (right:=powerIntervalFromScaled (7217054884181/10000000000000:ℚ) (9028782170334,9029233477605)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7419632623503/5000000000000:ℚ), (7425890652817/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14105619797001/10000000000000:ℚ), (14107995017349/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14105619797001,14107995017349)) (right:=powerIntervalFromScaled (3:ℚ) (14105619797001,14107995017349)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(3249229520239/2000000000000:ℚ), (1015555203827/625000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5415382533731/10000000000000:ℚ), (5416294420411/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(125584689847/312500000000:ℚ), (4020047230557/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2574109347183/5000000000000:ℚ), (2580367376497/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(194153304479/2000000000000:ℚ), (973208478541/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-973221097203/10000000000000:ℚ), (-6081067873/62500000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3108224879193/10000000000000:ℚ), (-1552952708067/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-599769096389/5000000000000:ℚ), (-1198572726421/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4760575707341/5000000000000:ℚ), (4760869090117/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨12955922945627, 10000000000000, 1⟩ ⟨5182673270743, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2680319093253/2500000000000:ℚ), (-10719724141103/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-45860692699/10000000000000:ℚ), (-4572578013/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-45860692699/5000000000000:ℚ), (-4572578013/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(63353359608559/10000000000000:ℚ), (31711005578591/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(63261638223161/10000000000000:ℚ), (31665279798461/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(25242876345687/1250000000000:ℚ), (20226197471267/1000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(22058879458907/10000000000000:ℚ), (22117684184829/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(11065931418817/5000000000000:ℚ), (11071351576459/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨45724039872901, 40000000000000, 3⟩ ⟨91547266098301, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-83823694011/10000000000000:ℚ), (-2835730561/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(264846513669/10000000000000:ℚ), (266398745579/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(106434135283/10000000000000:ℚ), (107093553939/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(27397310249/5000000000000:ℚ), (13817035641/2500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5979952769443/10000000000000:ℚ), (186915310153/312500000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8873810531033/10000000000000:ℚ), (1776656197803/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2658975111773/2500000000000:ℚ), (10707097720207/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4719048269721/5000000000000:ℚ), (1902283152509/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(474644557997/500000000000:ℚ), (9566683905109/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2650415572501/10000000000000:ℚ), (2663318319077/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(2227693525203/625000000000:ℚ), (36095033565177/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1276792743383/5000000000000:ℚ), (-2547651809451/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7746387024809, 5000000000000, -1⟩ ⟨1937746211217, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-566143917561/5000000000000:ℚ), (-563534642783/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3616244273421/10000000000000:ℚ), (-3597816485017/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(1403/640:ℚ), (351/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1142197872257/2000000000000:ℚ), (2860352495269/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7746387024809/10000000000000:ℚ) (5710989361285,5713268487745)) (right:=powerIntervalFromScaled (1937746211217/2500000000000:ℚ) (5718428199286,5720704990538)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(3426593616771/2000000000000:ℚ), (8581057485807/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-4155671849007/2000000000000:ℚ), (-2591348071109/1250000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7211976694353/5000000000000:ℚ), (7217054884181/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14405453681863/10000000000000:ℚ), (-14362357569367/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1634210095839/5000000000000:ℚ), (-3261381340857/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7211976694353, 5000000000000, -1⟩ ⟨7217054884181, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-5572036170503/5000000000000:ℚ), (-11093937377689/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(582459913437/2000000000000:ℚ), (2919625435623/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(562253788783/2500000000000:ℚ), (2253612975191/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(2030139093397/10000000000000:ℚ), (508709943029/2500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1133820081141/5000000000000:ℚ), (-1126111798507/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(644659404903/10000000000000:ℚ), (667401838609/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(942387641/100000000000:ℚ), (94713474271/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(942387641/50000000000:ℚ), (94713474271/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(17016042592273/5000000000000:ℚ), (17705077230767/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7746387024809/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7425890652817/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1805846695521/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (2227693525203/625000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(17705077230767/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7746387024809/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7425890652817/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1805846695521/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(2227693525203/625000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (17705077230767/5000000000000 : ℝ)≤(2227693525203/625000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell40 (p : ℝ) (ha : (511/160 : ℝ)≤p) (hb : p≤(409/128 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(511/160:ℚ), (409/128:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(128/409:ℚ), (160/511:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(150/15841:ℚ), (122/12679:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(28407297519/1000000000000:ℚ), (72166574651/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1935448425349/2500000000000:ℚ), (774638702481/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(2955162909871/5000000000000:ℚ), (5911845891257/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5910325819742,5911845891257)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5910325819742,5911845891257)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(24179666047/10000000000000:ℚ), (24251007439/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24179666047,24251007439)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24179666047,24251007439)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(4574931048983/500000000000:ℚ), (45798885777273/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (91498620979660,91597771554546)) (right:=powerIntervalFromScaled (2:ℚ) (91498620979660,91597771554546)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2206907655529/5000000000000:ℚ), (552994173589/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1935448425349/2500000000000:ℚ) (4413815311058,4415580857015)) (right:=powerIntervalFromScaled (774638702481/1000000000000:ℚ) (4422188593437,4423953388712)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(12955162909871/5000000000000:ℚ), (25911845891257/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(24179666047/5000000000000:ℚ), (24251007439/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(45773490155877/5000000000000:ℚ), (5727892098089/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7206907655529/5000000000000:ℚ), (1802994173589/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7206907655529/10000000000000:ℚ), (1802994173589/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6735499807437/5000000000000:ℚ), (13473210909669/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12955162909871/5000000000000:ℚ) (13470999614874,13472963427104)) (right:=powerIntervalFromScaled (25911845891257/10000000000000:ℚ) (13471246940365,13473210909669)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9998264305301/5000000000000:ℚ), (2501262481631/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45773490155877/5000000000000:ℚ) (19996528610602,20003309146599)) (right:=powerIntervalFromScaled (5727892098089/625000000000:ℚ) (20003313695123,20010099853048)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9025256554131/10000000000000:ℚ), (4513847732529/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7206907655529/10000000000000:ℚ) (9025256554131,9025709188333)) (right:=powerIntervalFromScaled (1802994173589/2500000000000:ℚ) (9027243703064,9027695465058)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7420847467121/5000000000000:ℚ), (928387852847/625000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(2820649459783/2000000000000:ℚ), (3526404949251/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14103247298915,14105619797004)) (right:=powerIntervalFromScaled (3:ℚ) (14103247298915,14105619797004)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(649736603061/400000000000:ℚ), (40615369003/25000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(216578867687/400000000000:ℚ), (2707691266867/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(100467359423/250000000000:ℚ), (804006040911/2000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(321612147153/625000000000:ℚ), (2579152532879/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(486152267471/5000000000000:ℚ), (974743445869/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-486485429841/5000000000000:ℚ), (-1945441373/20000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1554472975039/5000000000000:ℚ), (-3106626692509/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1199886860439/10000000000000:ℚ), (-1198921414377/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(595035297849/625000000000:ℚ), (2380287853671/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨12955162909871, 10000000000000, 1⟩ ⟨25911845891257, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10721038275123/10000000000000:ℚ), (-10719486179961/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-45725780137/10000000000000:ℚ), (-22795632227/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-45725780137/5000000000000:ℚ), (-22795632227/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(6342201115717/1000000000000:ℚ), (63490737098613/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(1979079987403/312500000000:ℚ), (12679910913941/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(101130987356293/5000000000000:ℚ), (202581389211011/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(2206985257937/1000000000000:ℚ), (2212868065349/1000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(5535667983873/2500000000000:ℚ), (11076756105513/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨45773490155877, 40000000000000, 3⟩ ⟨5727892098089, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-10457453957/1250000000000:ℚ), (-6995641001/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(132542305779/5000000000000:ℚ), (266636706721/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(106529403787/10000000000000:ℚ), (107188761467/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(27408920229/5000000000000:ℚ), (55291233127/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1195993959089/2000000000000:ℚ), (149532640577/250000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8875288741997/10000000000000:ℚ), (8884754375413/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2127165309661/2000000000000:ℚ), (10707046993121/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(47198015813/50000000000:ℚ), (9512948261989/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4747210501529/5000000000000:ℚ), (2392059873779/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1323959976913/5000000000000:ℚ), (2660811115143/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(7136486275951/2000000000000:ℚ), (36134927271087/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1279758439373/5000000000000:ℚ), (-2553585486763/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1935448425349, 1250000000000, -1⟩ ⟨774638702481, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-28307958423/250000000000:ℚ), (-1127105471957/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-180905546797/500000000000:ℚ), (-1799846550531/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(351/160:ℚ), (281/128:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5701282520951/10000000000000:ℚ), (5710989361289/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1935448425349/2500000000000:ℚ) (5701282520951,5703563059577)) (right:=powerIntervalFromScaled (774638702481/1000000000000:ℚ) (5708711144014,5710989361289)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17103847562853/10000000000000:ℚ), (17132968083867/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-20751079019807/10000000000000:ℚ), (-4140708132783/2000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7206907655529/5000000000000:ℚ), (1802994173589/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14396659435401/10000000000000:ℚ), (-14353582617729/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-51178926609/156250000000:ℚ), (-3268420191673/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7206907655529, 5000000000000, -1⟩ ⟨1802994173589, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-695514952733/625000000000:ℚ), (-11078131314753/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1458456802413/5000000000000:ℚ), (2924230337607/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(225361297519/1000000000000:ℚ), (564551574651/2500000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(50848588187/250000000000:ℚ), (509659969027/2500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-1134323613657/5000000000000:ℚ), (-2253229348421/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(81033297189/1250000000000:ℚ), (335500494593/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(47268805433/5000000000000:ℚ), (95012478527/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(47268805433/2500000000000:ℚ), (95012478527/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(34114801948239/10000000000000:ℚ), (35488573438623/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1935448425349/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(928387852847/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4513847732529/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (7136486275951/2000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(35488573438623/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1935448425349/2500000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (928387852847/625000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4513847732529/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(7136486275951/2000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (35488573438623/10000000000000 : ℝ)≤(7136486275951/2000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell41 (p : ℝ) (ha : (409/128 : ℝ)≤p) (hb : p≤(1023/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(409/128:ℚ), (1023/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/1023:ℚ), (128/409:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(122/12679:ℚ), (10/1023:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(288666298603/10000000000000:ℚ), (58651026393/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1547440973607/2000000000000:ℚ), (7741793701397/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(236352245563/400000000000:ℚ), (1182065163949/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5908806139075,5910325819745)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5908806139075,5910325819745)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(24108534529/10000000000000:ℚ), (483593321/200000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24108534529,24179666050)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24108534529,24179666050)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(91597771554543/10000000000000:ℚ), (22924257392971/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (91597771554543,91697029571884)) (right:=powerIntervalFromScaled (2:ℚ) (91597771554543,91697029571884)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4403695517623/10000000000000:ℚ), (2206907655531/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1547440973607/2000000000000:ℚ) (4403695517623,4405461096938)) (right:=powerIntervalFromScaled (7741793701397/10000000000000:ℚ) (4412050471049,4413815311062)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(1036352245563/400000000000:ℚ), (5182065163949/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(24108534529/5000000000000:ℚ), (483593321/100000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(91645988623601/10000000000000:ℚ), (5734086806499/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14403695517623/10000000000000:ℚ), (7206907655531/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7201847758811/10000000000000:ℚ), (7206907655531/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6734395446557/5000000000000:ℚ), (13470999614877/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1036352245563/400000000000:ℚ) (13468790893114,13470752343014)) (right:=powerIntervalFromScaled (5182065163949/2000000000000:ℚ) (13469038008132,13470999614877)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9998258510377/5000000000000:ℚ), (20010081586319/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91645988623601/10000000000000:ℚ) (19996517020754,20003294230927)) (right:=powerIntervalFromScaled (5734086806499/625000000000:ℚ) (20003298759742,20010081586319)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(281991423013/312500000000:ℚ), (9026161402741/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7201847758811/10000000000000:ℚ) (9023725536416,9024178620908)) (right:=powerIntervalFromScaled (7206907655531/10000000000000:ℚ) (9025709188331,9026161402741)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(1484412262819/1000000000000:ℚ), (2971325599323/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(3525219379611/2500000000000:ℚ), (7051623649459/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14100877518444,14103247298918)) (right:=powerIntervalFromScaled (3:ℚ) (14100877518444,14103247298918)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16240685681867/10000000000000:ℚ), (16243415076529/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1082712378791/2000000000000:ℚ), (5414471692177/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(200933933959/500000000000:ℚ), (80400263619/200000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1028674400677/2000000000000:ℚ), (515587737181/1000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(973838597259/10000000000000:ℚ), (30508576987/312500000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-486360343251/5000000000000:ℚ), (-194494115529/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1554833222331/5000000000000:ℚ), (-3107347392631/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1200235328471/10000000000000:ℚ), (-1199269902759/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(2379994558231/2500000000000:ℚ), (9520564765587/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨1036352245563, 800000000000, 1⟩ ⟨5182065163949, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5360400047029/5000000000000:ℚ), (-10719248135683/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-45591264461/10000000000000:ℚ), (-22728572247/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-45591264461/5000000000000:ℚ), (-22728572247/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(63490737098601/10000000000000:ℚ), (63559537513479/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(63399554569679/10000000000000:ℚ), (63468623224491/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(202581389210927/10000000000000:ℚ), (40580250974159/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(22080825165277/10000000000000:ℚ), (11069838293967/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(1107674055953/500000000000:ℚ), (4432864271001/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨91645988623601, 80000000000000, 3⟩ ⟨5734086806499, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-2609255929/312500000000:ℚ), (-6902265563/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(265322792623/10000000000000:ℚ), (266874750999/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(106624704981/10000000000000:ℚ), (26821000417/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(27420526123/5000000000000:ℚ), (6914289457/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(119599736381/200000000000:ℚ), (299066066041/500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8876765765693/10000000000000:ℚ), (1777245315833/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(2127150389191/2000000000000:ℚ), (2676748890733/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(75528863013/80000000000:ℚ), (9514478855433/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9495948928871/10000000000000:ℚ), (9569793171089/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(66135688913/250000000000:ℚ), (531661429463/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(35721789855857/10000000000000:ℚ), (4521855620041/1250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1282722993879/5000000000000:ℚ), (-319939609843/1250000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1547440973607, 1000000000000, -1⟩ ⟨7741793701397, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1132340478047/10000000000000:ℚ), (-56356665031/500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3619950965757/10000000000000:ℚ), (-3601543124637/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(281/128:ℚ), (703/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(2845792241987/5000000000000:ℚ), (1425320630239/2500000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1547440973607/2000000000000:ℚ) (5691584483974,5693866418269)) (right:=powerIntervalFromScaled (7741793701397/10000000000000:ℚ) (5699002894191,5701282520956)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(8537376725961/5000000000000:ℚ), (4275961890717/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-165790388229/80000000000:ℚ), (-20676296576559/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7201847758811/5000000000000:ℚ), (7206907655531/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-575513374419/400000000000:ℚ), (-3586194239753/2500000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1641237333643/5000000000000:ℚ), (-818862825743/2500000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7201847758811, 5000000000000, -1⟩ ⟨7206907655531, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11112383057503/10000000000000:ℚ), (-5531151145863/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2921515791777/10000000000000:ℚ), (91525730961/312500000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2258206298603/10000000000000:ℚ), (452559026393/2000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(2037743384319/10000000000000:ℚ), (1021217704123/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-283704057833/1250000000000:ℚ), (-225421333103/1000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(651883329113/10000000000000:ℚ), (337305029861/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(94836161351/10000000000000:ℚ), (3812447313/400000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(94836161351/5000000000000:ℚ), (3812447313/200000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(34197630844111/10000000000000:ℚ), (35567132310701/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1547440973607/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(2971325599323/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9026161402741/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (35721789855857/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(35567132310701/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1547440973607/2000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2971325599323/2000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9026161402741/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(35721789855857/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (35567132310701/10000000000000 : ℝ)≤(35721789855857/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell42 (p : ℝ) (ha : (1023/320 : ℝ)≤p) (hb : p≤(2047/640 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1023/320:ℚ), (2047/640:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(640/2047:ℚ), (320/1023:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(10/1023:ℚ), (630/63457:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(73313782991/2500000000000:ℚ), (148919740927/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(3866310259073/5000000000000:ℚ), (1934301217009/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5907286849153/10000000000000:ℚ), (2954403069539/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5907286849153,5908806139078)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5907286849153,5908806139078)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(4807522453/2000000000000:ℚ), (6027133633/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (24037612265,24108534532)) (right:=powerIntervalFromScaled (607/4000:ℚ) (24037612265,24108534532)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(91697029571881/10000000000000:ℚ), (45898197574053/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (91697029571881,91796395148106)) (right:=powerIntervalFromScaled (2:ℚ) (91697029571881,91796395148106)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4393593990587/10000000000000:ℚ), (1100923879407/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3866310259073/5000000000000:ℚ) (4393593990587,4395359590279)) (right:=powerIntervalFromScaled (1934301217009/2500000000000:ℚ) (4401930645905,4403695517628)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25907286849153/10000000000000:ℚ), (12954403069539/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(4807522453/1000000000000:ℚ), (6027133633/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(91745104796411/10000000000000:ℚ), (9184461221717/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14393593990587/10000000000000:ℚ), (3600923879407/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7196796995293/10000000000000:ℚ), (3600923879407/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6733292369997/5000000000000:ℚ), (13468790893117/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25907286849153/10000000000000:ℚ) (13466584739994,13468543831681)) (right:=powerIntervalFromScaled (12954403069539/5000000000000:ℚ) (13466831644816,13468790893117)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19996505495607/10000000000000:ℚ), (20010063390997/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91745104796411/10000000000000:ℚ) (19996505495607,20003279383261)) (right:=powerIntervalFromScaled (9184461221717/1000000000000:ℚ) (20003283892454,20010063390997)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(225554961577/250000000000:ℚ), (4512315642717/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7196796995293/10000000000000:ℚ) (9022198463080,9022651995569)) (right:=powerIntervalFromScaled (3600923879407/5000000000000:ℚ) (9024178620907,9024631285434)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7423274165547/5000000000000:ℚ), (14859048361067/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(3524627612739/2500000000000:ℚ), (14100877518447/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14098510450956,14100877518447)) (right:=powerIntervalFromScaled (3:ℚ) (14098510450956,14100877518447)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(1014872463243/625000000000:ℚ), (1015042855117/625000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(338290821081/625000000000:ℚ), (2706780946979/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(15697902273/39062500000:ℚ), (200999807987/500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5140951638933/10000000000000:ℚ), (2576725834453/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(487684357283/5000000000000:ℚ), (24445038423/250000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-972470577647/10000000000000:ℚ), (-972220533099/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3110386363193/10000000000000:ℚ), (-12432270067/40000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-600291798463/5000000000000:ℚ), (-4686008561/39062500000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9519391816683/10000000000000:ℚ), (4759989116463/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25907286849153, 20000000000000, 1⟩ ⟨12954403069539, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2680140457463/2500000000000:ℚ), (-10719010008299/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-90914289/20000000000:ℚ), (-22661709543/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-90914289/10000000000:ℚ), (-22661709543/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(63559537513467/10000000000000:ℚ), (31814206241241/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(63468623224467/10000000000000:ℚ), (6353776564431/1000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(202901254870717/10000000000000:ℚ), (203221572302973/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(22091797218431/10000000000000:ℚ), (553766799749/250000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(5541072596999/2500000000000:ℚ), (2217513058451/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨91745104796411, 80000000000000, 3⟩ ⟨9184461221717, 8000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-83333366079/10000000000000:ℚ), (-3404599509/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(265561056829/10000000000000:ℚ), (267112878383/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(2134400777/200000000000:ℚ), (26844818633/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(54864255863/10000000000000:ℚ), (11067478031/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(299000192013/500000000000:ℚ), (23364597727/39062500000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4439120801727/5000000000000:ℚ), (8887697601597/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(531783832111/500000000000:ℚ), (1338367928977/1250000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1180326335573/1250000000000:ℚ), (9516007545939/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9497474940447/10000000000000:ℚ), (4785672468047/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(330367296923/1250000000000:ℚ), (331975801297/1250000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8940292958987/2500000000000:ℚ), (565856041213/156250000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2571372816159/10000000000000:ℚ), (-641361496939/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨3866310259073, 2500000000000, -1⟩ ⟨1934301217009, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1132354294467/10000000000000:ℚ), (-563576403749/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-362176443871/1000000000000:ℚ), (-360336663147/1000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(703/320:ℚ), (1407/640:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5681895264713/10000000000000:ℚ), (2845792241989/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3866310259073/5000000000000:ℚ) (5681895264713,5684178578224)) (right:=powerIntervalFromScaled (1934301217009/2500000000000:ℚ) (5689303464215,5691584483978)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17045685794139/10000000000000:ℚ), (8537376725967/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5174129472661/2500000000000:ℚ), (-20649052425609/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7196796995293/5000000000000:ℚ), (3600923879407/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14378978526267/10000000000000:ℚ), (-14335940662129/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3289490277173/10000000000000:ℚ), (-41030933341/125000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7196796995293, 5000000000000, -1⟩ ⟨3600923879407, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11096503858987/10000000000000:ℚ), (-2761612596239/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1463053071849/5000000000000:ℚ), (73335115269/250000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(565698782991/2500000000000:ℚ), (1133689740927/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(2041538676187/10000000000000:ℚ), (204622638079/1000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-56764897327/250000000000:ℚ), (-1127587784773/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(327755125309/5000000000000:ℚ), (339114520607/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(19026882587/2000000000000:ℚ), (95609584561/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(19026882587/1000000000000:ℚ), (95609584561/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(34280572059163/10000000000000:ℚ), (8911457750801/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3866310259073/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14859048361067/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4512315642717/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8940292958987/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(8911457750801/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(3866310259073/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14859048361067/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4512315642717/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8940292958987/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (8911457750801/2500000000000 : ℝ)≤(8940292958987/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell43 (p : ℝ) (ha : (2047/640 : ℝ)≤p) (hb : p≤(16/5 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(2047/640:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(5/16:ℚ), (640/2047:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(630/63457:ℚ), (5/496:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(297839481853/10000000000000:ℚ), (302419354839/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7728040645161/10000000000000:ℚ), (7732620518147/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(1476441987469/2500000000000:ℚ), (1476821712289/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5905767949876,5907286849156)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5905767949876,5907286849156)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(23966898639/10000000000000:ℚ), (6009403067/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (23966898639,24037612268)) (right:=powerIntervalFromScaled (607/4000:ℚ) (23966898639,24037612268)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(91796395148103/10000000000000:ℚ), (22973967099941/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (91796395148103,91895868399764)) (right:=powerIntervalFromScaled (2:ℚ) (91796395148103,91895868399764)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(43835107121/100000000000:ℚ), (68649906103/156250000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7728040645161/10000000000000:ℚ) (4383510712100,4385276319244)) (right:=powerIntervalFromScaled (7732620518147/10000000000000:ℚ) (4391829100135,4393593990592)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(6476441987469/2500000000000:ℚ), (6476821712289/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(23966898639/5000000000000:ℚ), (6009403067/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(91844328945381/10000000000000:ℚ), (919439436243/100000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(143835107121/100000000000:ℚ), (224899906103/156250000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(143835107121/200000000000:ℚ), (224899906103/312500000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(3366095287783/2500000000000:ℚ), (13466584739997/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6476441987469/2500000000000:ℚ) (13464381151132,13466337888712)) (right:=powerIntervalFromScaled (6476821712289/2500000000000:ℚ) (13464627846032,13466584739997)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19996494034853/10000000000000:ℚ), (500251131669/250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91844328945381/10000000000000:ℚ) (19996494034853,20003264603287)) (right:=powerIntervalFromScaled (919439436243/100000000000:ℚ) (20003269092943,20010045266760)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(2255168832223/2500000000000:ℚ), (4511552553959/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143835107121/200000000000:ℚ) (9020675328892,9021129307089)) (right:=powerIntervalFromScaled (224899906103/312500000000:ℚ) (9022651995567,9023105107918)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14848972045199/10000000000000:ℚ), (7430733370571/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7048073045913/5000000000000:ℚ), (14098510450959/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14096146091826,14098510450959)) (right:=powerIntervalFromScaled (3:ℚ) (14096146091826,14098510450959)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(811761813063/500000000000:ℚ), (16237959411893/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(270587271021/500000000000:ℚ), (2706326568649/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018647285043/10000000000000:ℚ), (4019979140923/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2569266629429/5000000000000:ℚ), (5151027954801/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(488447446041/5000000000000:ℚ), (244831167777/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-972220533101/10000000000000:ℚ), (-194394110569/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-777776426481/2500000000000:ℚ), (-621757413023/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1200931665853/10000000000000:ℚ), (-599983140499/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9518805516847/10000000000000:ℚ), (1903878363337/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨6476441987469, 5000000000000, 1⟩ ⟨6476821712289, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5360161741269/5000000000000:ℚ), (-2143754359569/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-45323419093/10000000000000:ℚ), (-4519008707/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-45323419093/5000000000000:ℚ), (-4519008707/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(6362841248247/1000000000000:ℚ), (6369736208641/1000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(15884441411071/2500000000000:ℚ), (6360698191227/1000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(203221572302889/10000000000000:ℚ), (6360698191227/312500000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(1381423046289/625000000000:ℚ), (277020835767/125000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(5543774935489/2500000000000:ℚ), (22185939899197/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨91844328945381, 80000000000000, 3⟩ ⟨919439436243, 800000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-83171158573/10000000000000:ℚ), (-3358220149/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(265799404143/10000000000000:ℚ), (267351088837/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(53407702691/5000000000000:ℚ), (107474580043/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(54887451311/10000000000000:ℚ), (3460028539/625000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5980020859077/10000000000000:ℚ), (5981352714957/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4439858128307/5000000000000:ℚ), (4444583722019/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(1329450079909/1250000000000:ℚ), (5353445300971/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9444111589539/10000000000000:ℚ), (4758767168283/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(189979980817/200000000000:ℚ), (957289479319/1000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1320226202619/5000000000000:ℚ), (530661779823/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(111876804139/31250000000:ℚ), (36254752307597/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2577297366307/10000000000000:ℚ), (-2571372816157/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7728040645161, 5000000000000, -1⟩ ⟨7732620518147, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-566179911029/5000000000000:ℚ), (-563582014221/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1811775715293/5000000000000:ℚ), (-3605163697219/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(1407/640:ℚ), (11/5:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5672214877447/10000000000000:ℚ), (5681895264717/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7728040645161/10000000000000:ℚ) (5672214877447,5674499553765)) (right:=powerIntervalFromScaled (7732620518147/10000000000000:ℚ) (5679612868404,5681895264717)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17016644632341/10000000000000:ℚ), (17045685794151/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-20669237224737/10000000000000:ℚ), (-515545208239/250000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(143835107121/100000000000:ℚ), (224899906103/156250000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14370092002191/10000000000000:ℚ), (-14327073796189/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1648249062627/5000000000000:ℚ), (-205593142323/625000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨143835107121, 100000000000, -1⟩ ⟨224899906103, 156250000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11080601725023/10000000000000:ℚ), (-2206115134187/2000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1465342338123/5000000000000:ℚ), (734493503331/2500000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2267379481853/10000000000000:ℚ), (2271959354839/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1022664707659/5000000000000:ℚ), (2050012805963/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-141971096463/625000000000:ℚ), (-451223217753/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(329573566419/5000000000000:ℚ), (681857924559/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(95432363017/10000000000000:ℚ), (19181536229/2000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(95432363017/5000000000000:ℚ), (19181536229/1000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(1073863305591/312500000000:ℚ), (35724669441411/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7728040645161/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7430733370571/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4511552553959/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (111876804139/31250000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(35724669441411/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7728040645161/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7430733370571/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4511552553959/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(111876804139/31250000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (35724669441411/10000000000000 : ℝ)≤(111876804139/31250000000 : ℝ)).trans h114Lo))


end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalConstruction

theorem solution : ∀ p : ℝ, (2037/640:ℝ)≤p → p≤(16/5:ℝ) →
    let t : ℝ := 3393/4000
    let q : ℝ := 401523/500000-3*(1/(31/10)-1/p)
    let b := HlawkaSchatten.DiagonalConstruction.cyclicB p t/HlawkaSchatten.DiagonalConstruction.cyclicA p t
    let c := (3:ℝ)^(1/p)*|2-t|/3/HlawkaSchatten.DiagonalConstruction.cyclicA p t
    let u := p*(t^p*Real.log t)/(t^p+2)-Real.log (t^p+2)
    let v := p*(2*(|1-t|^p*Real.log |1-t|)+2^p*Real.log 2)/(2*|1-t|^p+2^p)-Real.log (2*|1-t|^p+2^p)
    let cyclic := (c*(Real.log 3+u)*(2-b)+(1-c)*b*(v-u))/(2-b)^2
    let average := (1+q^p)/2
    let root := HlawkaSchatten.DiagonalConstruction.scalarEnvelopeRoot p q
    let logRate := (p*(q^p*Real.log q)-3*q^(p-1))/(2*average)-Real.log average
    let envelope := (3*(1-root)+(1-q)*root*logRate)/(2*(1-root)^2)
    0<q ∧ b<2 ∧ root<1 ∧ (33/10:ℝ)≤cyclic ∧ envelope≤cyclic := by
  intro p hpL hpU
  by_cases cut0 : p≤(1019/320 : ℝ)
  · exact lower310RateCell33 p hpL cut0
  by_cases cut1 : p≤(2039/640 : ℝ)
  · exact lower310RateCell34 p (le_of_not_ge cut0) cut1
  by_cases cut2 : p≤(51/16 : ℝ)
  · exact lower310RateCell35 p (le_of_not_ge cut1) cut2
  by_cases cut3 : p≤(2041/640 : ℝ)
  · exact lower310RateCell36 p (le_of_not_ge cut2) cut3
  by_cases cut4 : p≤(1021/320 : ℝ)
  · exact lower310RateCell37 p (le_of_not_ge cut3) cut4
  by_cases cut5 : p≤(2043/640 : ℝ)
  · exact lower310RateCell38 p (le_of_not_ge cut4) cut5
  by_cases cut6 : p≤(511/160 : ℝ)
  · exact lower310RateCell39 p (le_of_not_ge cut5) cut6
  by_cases cut7 : p≤(409/128 : ℝ)
  · exact lower310RateCell40 p (le_of_not_ge cut6) cut7
  by_cases cut8 : p≤(1023/320 : ℝ)
  · exact lower310RateCell41 p (le_of_not_ge cut7) cut8
  by_cases cut9 : p≤(2047/640 : ℝ)
  · exact lower310RateCell42 p (le_of_not_ge cut8) cut9
  exact lower310RateCell43 p (le_of_not_ge cut9) hpU

#print axioms solution
