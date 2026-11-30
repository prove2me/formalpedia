-- Prove2me | solution 1 for Hlawka350.b3t9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:23:45.934113+00:00
-- url     : https://prove2.me/submissions/a002f5cc-f62a-4e7c-950b-9e751924fcb3

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

open scoped BigOperators

namespace HlawkaSchatten.LinearCertificate

structure Row (n : ℕ) where
  coefficient : Fin n → ℚ
  bound : ℚ

noncomputable def Row.eval {n : ℕ} (r : Row n) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (r.coefficient j : ℝ)*x j

def combined {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ) : Row n where
  coefficient j := ∑ i, weights i*(rows i).coefficient j
  bound := ∑ i, weights i*(rows i).bound

def certificateBound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) : ℚ :=
  (combined rows weights).bound + limit*(∑ j, |goal.coefficient j-(combined rows weights).coefficient j|)

theorem sound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) (x : Fin n → ℝ)
    (hweights : ∀ i, 0 ≤ weights i)
    (hrows : ∀ i, (rows i).eval x ≤ ((rows i).bound : ℝ))
    (hlimit : ∀ j, |x j| ≤ (limit : ℝ))
    (hcertificate : certificateBound rows weights limit goal ≤ goal.bound) :
    goal.eval x ≤ (goal.bound : ℝ) := by
  let c := combined rows weights
  have heval : c.eval x = ∑ i, (weights i : ℝ)*(rows i).eval x := by
    change (∑ j, ((∑ i, weights i*(rows i).coefficient j : ℚ) : ℝ)*x j) = _
    push_cast
    calc
      _ = ∑ j, ∑ i, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := by
        simp only [Finset.sum_mul]
      _ = ∑ i, ∑ j, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := Finset.sum_comm
      _ = _ := by simp only [Row.eval,Finset.mul_sum,mul_assoc]
  have hc : c.eval x ≤ (c.bound : ℝ) := by
    rw [heval]
    change _ ≤ ((∑ i, weights i*(rows i).bound : ℚ) : ℝ)
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i)
      (show (0:ℝ) ≤ (weights i : ℝ) by exact_mod_cast hweights i)
  have hres (j : Fin n) :
      ((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j ≤
        (limit : ℝ)*(|goal.coefficient j-c.coefficient j| : ℚ) := by
    calc
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j| := le_abs_self _
      _ = |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * |x j| := abs_mul _ _
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * (limit : ℝ) :=
        mul_le_mul_of_nonneg_left (hlimit j) (abs_nonneg _)
      _ = _ := by push_cast; exact mul_comm ..
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hres j)
  rw [← Finset.mul_sum] at hsum
  unfold Row.eval at hc ⊢
  have hcast : ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ (goal.bound : ℝ) := by
    exact_mod_cast hcertificate
  change ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ _ at hcast
  unfold certificateBound at hcast
  change ((c.bound + limit*(∑ j, |goal.coefficient j-c.coefficient j|) : ℚ) : ℝ) ≤ _ at hcast
  push_cast at hcast hsum
  simp_rw [sub_mul,Finset.sum_sub_distrib] at hsum
  linarith only [hc,hsum,hcast]


end HlawkaSchatten.LinearCertificate

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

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

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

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

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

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

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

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

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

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

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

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

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def powerGridPoint (n : ℕ) (i : Fin (n+1)) : ℚ := 1+(i.val:ℚ)/n

structure PowerGrid (n : ℕ) where
  data : Fin (n+1) → ℕ × ℕ

def PowerGrid.cert {n : ℕ} (grid : PowerGrid n) (i : Fin (n+1)) : PowerIntervalCertificate :=
  powerIntervalFromScaled (powerGridPoint n i) (grid.data i)

def PowerGrid.Valid {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Prop :=
  (∀ i,(grid.cert i).Valid (powerGridPoint n i) lo hi) ∧
    0<(grid.cert (Fin.last n)).values.lo

instance {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Decidable (grid.Valid lo hi) := by
  unfold PowerGrid.Valid
  infer_instance

structure MantissaCell (n : ℕ) where
  base : LogWitness
  index : Fin n

def MantissaCell.mantissa {n : ℕ} (c : MantissaCell n) : ℚ := (c.base.num:ℚ)/c.base.den
def MantissaCell.left {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.castSucc
def MantissaCell.right {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.succ
def MantissaCell.fraction {n : ℕ} (c : MantissaCell n) : ℚ := (c.right-c.mantissa)/(c.right-c.left)

def MantissaCell.Valid {n : ℕ} (c : MantissaCell n) (x : ℚ) : Prop :=
  c.base.Valid x ∧ c.left≤c.mantissa ∧ c.mantissa≤c.right

instance {n : ℕ} (c : MantissaCell n) (x : ℚ) : Decidable (c.Valid x) := by
  unfold MantissaCell.Valid
  infer_instance

def mantissaCell (n : ℕ) (h : 0<n) (x : ℚ) : MantissaCell n :=
  let a := logWitnessFor x
  let j := (((a.num:ℚ)/a.den-1)*(n:ℚ)).floor.toNat
  ⟨a,⟨min (n-1) j,(Nat.min_le_left _ _).trans_lt (Nat.sub_lt h (by decide))⟩⟩

theorem PowerGrid.last_is_two {n : ℕ} (hn : 0<n) : powerGridPoint n (Fin.last n)=2 := by
  have hN : (0:ℚ)<n := by exact_mod_cast hn
  unfold powerGridPoint
  change 1+(n:ℚ)/n=2
  rw [div_self hN.ne']
  norm_num


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q


end HlawkaSchatten.Threshold

end

section

open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def signedMoment (q t : ℝ) : ℝ :=
  if 0≤t then t^(q-1) else -(-t)^(q-1)

theorem signedMoment_mono {q : ℝ} (hq : 1≤q) : Monotone (signedMoment q) := by
  intro s t h
  unfold signedMoment
  have hp : 0≤q-1 := sub_nonneg.mpr hq
  by_cases hs : 0≤s
  · rw [if_pos hs,if_pos (hs.trans h)]
    exact Real.rpow_le_rpow hs h hp
  · by_cases ht : 0≤t
    · rw [if_neg hs,if_pos ht]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (by linarith only [hs]) _)).trans
        (Real.rpow_nonneg ht _)
    · rw [if_neg hs,if_neg ht]
      exact neg_le_neg (Real.rpow_le_rpow (by linarith only [ht]) (by linarith only [h]) hp)

theorem hasDerivAt_moment {q : ℝ} (hq : 1<q) (t : ℝ) :
    HasDerivAt (moment q) (q*signedMoment q t) t := by
  have hv : q*signedMoment q t=q*|t|^(q-2)*t := by
    unfold signedMoment
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [if_neg (not_le.mpr ht),abs_of_neg ht,show q-1=q-2+1 by ring,
        Real.rpow_add_one (neg_ne_zero.mpr ht.ne)]
      ring
    · simp [Real.zero_rpow (sub_ne_zero.mpr hq.ne')]
    · rw [if_pos ht.le,abs_of_pos ht,show q-1=q-2+1 by ring,Real.rpow_add_one ht.ne']
      ring
  rw [hv]
  exact hasDerivAt_abs_rpow t hq


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem rpow_sub_upper {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : B≤x) (hxy : x≤y) :
    y^(q-1)-x^(q-1)≤(q-1)*B^(q-2)*(y-x) := by
  let C := (q-1)*B^(q-2)
  let f := fun x : ℝ => C*x-x^(q-1)
  have hd {z : ℝ} (hz : 0<z) : HasDerivAt f (C-(q-1)*z^(q-2)) z := by
    have H := ((hasDerivAt_id z).const_mul C).sub
      (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne'))
    convert H using 1 <;> first | rfl |
      simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
  have hm : MonotoneOn f (Ici B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici B)
      (fun x h => (hd (hB.trans_le h)).continuousAt.continuousWithinAt)
      (fun x h => (hd (hB.trans_le (interior_subset h))).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' : B≤z := interior_subset hz
    rw [(hd (hB.trans_le hz')).deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB hz' (sub_nonpos.mpr hq₂)) (sub_nonneg.mpr hq.le))
  have H := hm hx (hx.trans hxy) hxy
  change C*x-x^(q-1)≤C*y-y^(q-1) at H
  linarith only [H]


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_lipschitz_separated {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤y) ∨ (x≤ -B ∧ y≤ -B)) :
    |signedMoment q y-signedMoment q x|≤(q-1)*B^(q-2)*|y-x| := by
  have positive {x y : ℝ} (hx : B≤x) (hy : B≤y) :
      |y^(q-1)-x^(q-1)|≤(q-1)*B^(q-2)*|y-x| := by
    have he := sub_nonneg.mpr hq.le
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hx) h he)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hx h
    · rw [abs_sub_comm (y^(q-1)),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hy) h he)),
        abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hy h
  unfold signedMoment
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [if_pos (hB.le.trans hy),if_pos (hB.le.trans hx)]
    exact positive hx hy
  · have hx₀ : ¬0≤x := not_le.mpr (hx.trans_lt (neg_lt_zero.mpr hB))
    have hy₀ : ¬0≤y := not_le.mpr (hy.trans_lt (neg_lt_zero.mpr hB))
    rw [if_neg hx₀,if_neg hy₀,neg_sub_neg]
    have H := positive (x:= -y) (y:= -x) (le_neg.mp hy) (le_neg.mp hx)
    convert H using 1 <;> first | rfl | ring


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem moment_taylor_upper_smooth {q B x d : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤x+d) ∨ (x≤ -B ∧ x+d≤ -B)) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+
      q*(q-1)/2*B^(q-2)*d^2 := by
  let C := (q-1)*B^(q-2)
  let α := q*signedMoment q x*d
  let β := q*C*d^2/2
  let f := fun t : ℝ => moment q x+α*t+β*t^2-moment q (x+d*t)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hB.le _)
  have hq₀ := zero_lt_one.trans hq
  have hder (t : ℝ) : HasDerivAt f
      (q*C*d^2*t-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have H := ((hasDerivAt_id t).const_mul α).const_add (moment q x)
    have G := ((hasDerivAt_id t).pow 2).const_mul β
    have J : HasDerivAt (fun t : ℝ => x+d*t) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have K := (hasDerivAt_moment hq (x+d*t)).comp t J
    convert (H.add G).sub K using 1 <;> first | rfl |
      simp only [id_eq,show 2-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one] <;>
      dsimp [α,β] <;> ring
  have hm : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ : t∈Icc (0:ℝ) 1 := interior_subset ht
    have hRepr : x+d*t=(1-t)*x+t*(x+d) := by ring
    have hSep : (B≤x ∧ B≤x+d*t) ∨ (x≤ -B ∧ x+d*t≤ -B) := by
      rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · left
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
      · right
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
    have H := signedMoment_lipschitz_separated hq hq₂ hB hSep
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀] at H
    let J := signedMoment q (x+d*t)-signedMoment q x
    have E : q*d*J≤q*C*d^2*t := by
      calc
        _ = q*(d*J) := by ring
        _ ≤ q*(|d| * |J|) := mul_le_mul_of_nonneg_left (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (C*(|d| * t))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = q*C*|d|^2*t := by ring
        _ = _ := by rw [sq_abs]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr E
  have H := hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have HH : moment q (x+d)≤moment q x+α+β := by
    simpa only [f,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_self,
      mul_one,one_pow,sub_nonneg] using H
  dsimp [α,β,C] at HH
  linarith only [HH]


end HlawkaSchatten.Threshold

end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem rpow_quadratic_upper {q a x : ℝ} (hq : 1<q) (hq₂ : q≤2) (ha : 0<a) (hax : a≤x) :
    x^q≤a^q*(1+q*(x/a-1)+(q*(q-1)/2)*(x/a-1)^2) := by
  have hx : 0≤x := ha.le.trans hax
  have H := moment_taylor_upper_smooth (q:=q) (B:=a) (x:=a) (d:=x-a)
    hq hq₂ ha (Or.inl ⟨le_rfl,by linarith only [hax]⟩)
  rw [show a+(x-a)=x by ring] at H
  simp only [moment,abs_of_nonneg hx,abs_of_pos ha,signedMoment,if_pos ha.le] at H
  rw [Real.rpow_sub ha q 1,Real.rpow_sub ha q 2,Real.rpow_one,Real.rpow_two] at H
  convert H using 1
  field_simp [ha.ne'] <;> ring

def supportPowerUpper {n : ℕ} (grid : PowerGrid n) (c : MantissaCell n) (q : ℚ) : ℚ :=
  let d := c.mantissa/c.left-1
  (grid.cert c.index.castSucc).values.hi*(1+q*d+q*(q-1)/2*d^2)*
    (grid.cert (Fin.last n)).values.lo ^ c.base.shift

/-- The table gives one power at the left endpoint of the mantissa cell.
    A quadratic upper Taylor bound handles every interior support value. -/
theorem supportPowerUpper_sound {n : ℕ} {grid : PowerGrid n} {x q : ℚ}
    (hn : 0 < n) (hq : 1<q) (hq₂ : q≤2) (hg : grid.Valid q q)
    (c : MantissaCell n) (hc : c.Valid x) (hk : c.base.shift≤0) :
    (x:ℝ)^(q:ℝ)≤(supportPowerUpper grid c q : ℝ) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hq₂' : (q:ℝ)≤2 := by exact_mod_cast hq₂
  have hq₀ : 0<q := zero_lt_one.trans hq
  have ha : 0<(c.left:ℝ) := by
    unfold MantissaCell.left powerGridPoint
    push_cast
    positivity
  have hax : (c.left:ℝ)≤(c.mantissa:ℝ) := by exact_mod_cast hc.2.1
  have hx : (x:ℝ)=(c.mantissa:ℝ)*(2:ℝ)^c.base.shift := by
    rw [hc.1.2.2.2]
    simp [LogWitness.rational,MantissaCell.mantissa]
  have hExp : ((2:ℝ)^c.base.shift)^(q:ℝ)=(2^(q:ℝ))^c.base.shift := by
    rw [←Real.rpow_intCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
      Real.rpow_mul (by norm_num),Real.rpow_intCast]
  have hA := PowerIntervalCertificate.sound (hg.1 c.index.castSucc) hq₀
    (le_rfl : (q:ℝ)≤q) (le_rfl : (q:ℝ)≤q)
  have hb := PowerIntervalCertificate.sound (hg.1 (Fin.last n)) hq₀
    (le_rfl : (q:ℝ)≤q) (le_rfl : (q:ℝ)≤q)
  rw [PowerGrid.last_is_two hn] at hb
  let B : ℝ := ((grid.cert (Fin.last n)).values.lo : ℝ)
  have hB : 0<B := by
    change (0:ℝ)<((grid.cert (Fin.last n)).values.lo:ℝ)
    exact_mod_cast hg.2
  have h₂ : (0:ℝ)<2^(q:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hScale : (2^(q:ℝ))^c.base.shift≤B^c.base.shift := by
    let k := -c.base.shift
    have hPow : B^k≤(2^(q:ℝ))^k := zpow_le_zpow_left₀ (neg_nonneg.mpr hk) hB.le (by simpa using hb.1)
    calc
      _ = ((2^(q:ℝ))^k)⁻¹ := by rw [←zpow_neg]; simp [k]
      _ ≤ (B^k)⁻¹ := (inv_le_inv₀ (zpow_pos h₂ _) (zpow_pos hB _)).mpr hPow
      _ = _ := by rw [←zpow_neg]; simp [k]
  have hd : 0≤(c.mantissa:ℝ)/(c.left:ℝ)-1 :=
    sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by simpa using hax))
  have hpoly : 0≤1+(q:ℝ)*((c.mantissa:ℝ)/(c.left:ℝ)-1)+
      (q:ℝ)*(q-1)/2*((c.mantissa:ℝ)/(c.left:ℝ)-1)^2 := by positivity
  have hUpper := (rpow_quadratic_upper hq' hq₂' ha hax).trans
    (mul_le_mul_of_nonneg_right hA.2 hpoly)
  rw [hx,Real.mul_rpow (ha.le.trans hax) (zpow_nonneg (by norm_num) _),hExp]
  unfold supportPowerUpper
  push_cast
  exact mul_le_mul hUpper hScale (zpow_nonneg h₂.le _)
    (mul_nonneg (Real.rpow_nonneg ha.le _ |>.trans hA.2) hpoly)


end HlawkaSchatten.MiddlePrimal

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

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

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

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm

theorem power12over11_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^11) : x^(12/11 : ℝ) ≤ y := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num : (0 : ℝ) ≤ 1/11)
  rw [← Real.rpow_natCast x 12, ← Real.rpow_natCast y 11,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hr
  norm_num at hr ⊢
  exact hr

theorem norm_support12 (w v x : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, |w i|^12 ≤ (v i)^11)
    (hs : (∑ i, v i) ≤ 1) : (∑ i, w i*x i) ≤ lpNorm 12 x := by
  apply norm_support (q := 12/11)
    (Real.holderConjugate_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun i _ => power12over11_upper (abs_nonneg _) (hv i) (hp i)).trans hs

theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel


theorem oriented_frame {p q k d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : RelativeOrientedData p q k d X) : Frame p k (3*q) d X := by
  constructor
  · simpa [Fin.sum_univ_three] using h.sum
  · simpa [total_eq] using h.norm_le_total
  · simpa [total_eq] using h.total_one
  · simpa [total_eq] using h.total_cap.le
  · intro i;fin_cases i
    · simpa [pair0] using h.main0
    · simpa [pair1] using h.main1
    · simpa [pair2] using h.main2
  · intro i h';fin_cases i
    · simpa [pair0] using h.max0 h'
    · simpa [pair1] using h.max1 h'
    · simpa [pair2] using h.max2 h'
  · simpa [total_eq,Fin.sum_univ_three,pair0,pair1,pair2] using h.linear_failure

theorem total_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) :
    total (relabel e X) = total X ∘ e := by
  ext h
  simp only [total,Finset.sum_apply,relabel,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => X j (e h))

theorem pair_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (relabel e X) i = pair X (e i) ∘ e := by
  ext h
  simp [pair,total_relabel,relabel]

theorem frame_relabel {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : Frame p k A d X) (e : Equiv.Perm (Fin 3)) : Frame p k A d (relabel e X) := by
  have hr (j : Fin 3) : lpNorm p (relabel e X j) = lpNorm p (X (e j)) :=
    lpNorm_comp_equiv p (X (e j)) e
  have ht : lpNorm p (total (relabel e X)) = lpNorm p (total X) := by
    rw [total_relabel,lpNorm_comp_equiv]
  have hp (i : Fin 3) : lpNorm p (pair (relabel e X) i) = lpNorm p (pair X (e i)) := by
    rw [pair_relabel,lpNorm_comp_equiv]
  constructor
  · simp_rw [hr];rw [Equiv.sum_comp e (fun j => lpNorm p (X j))];exact h.sum
  · intro j;rw [hr,ht];exact h.row_total (e j)
  · rw [ht];exact h.total_one
  · rw [ht];exact h.total_cap
  · intro i;rw [hp,pair_relabel];exact h.main (e i)
  · intro i j;rw [pair_relabel];exact h.maximal (e i) (e j)
  · simp_rw [ht,hp];rw [Equiv.sum_comp e (fun i => lpNorm p (pair X i))];exact h.linear_failure

theorem frame_box_of_base {p k A d ell u v w rho : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

theorem frame_ratio_of_base {p k A d rho R : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)

theorem frame_linear_data {p k A d : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : Frame p k A d X) :
    LinearData k A d X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · exact h.main
  · exact h.maximal
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem linear_data_bounds {k A d T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : LinearData k A d X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]

theorem positive_pair_majorant {p a rho alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hc1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hc2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hm : ∀ i, 0 ≤ pair X i i)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ pair X i i+alpha*(pair X i j+pair X i l) := by
  rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ hij hil hjl]
  have hh := signed_majorant hp ha hap hrho hrho1 halpha hc1 hc2 (hm i)
    (hratio i j hij) (hratio i l hil)
  simpa only [abs_of_nonneg (hsign i j hij),abs_of_nonneg (hsign i l hil)] using hh

theorem frame_weaken {p k A d k' A' d' : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (h : Frame p k A d X) (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    Frame p k' A' d' X := by
  have f := frame_linear_data hp X h
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  constructor
  · exact h.sum
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap.trans hA
  · intro i
    exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (h.main i)
  · exact h.maximal
  · have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
    linarith only [hh,h.linear_failure]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]

theorem chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

theorem rational_powers_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a^m*d^n ≤ c^n*b^m) :
    ((a : ℝ)/b)^m ≤ ((c : ℝ)/d)^n := by
  rw [div_pow,div_pow]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)).mpr
  exact_mod_cast h

theorem rectangle_budgets {a lo hi c alpha pl ph : ℝ}
    (hl : lo^a ≤ pl) (hh : hi^a ≤ ph)
    (h00 : 1+2*pl ≤ (c+2*alpha*lo)^a)
    (h10 : 1+ph+pl ≤ (c+alpha*(hi+lo))^a)
    (h11 : 1+2*ph ≤ (c+2*alpha*hi)^a) :
    1+2*lo^a ≤ (c+2*alpha*lo)^a ∧
    1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a ∧
    1+2*hi^a ≤ (c+2*alpha*hi)^a := by
  constructor
  · linarith only [hl,h00]
  constructor
  · linarith only [hl,hh,h10]
  · linarith only [hh,h11]

theorem sum_two_bounds {x y X Y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hz : X+2*Y ≤ z) : x+2*y ≤ z := by
  linarith only [hx,hy,hz]

theorem three_bounds {x X : ℝ} (hx : x ≤ X) (hX : 3*X ≤ 1) : x+x+x ≤ 1 := by
  linarith only [hx,hX]

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring

theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring

theorem scalarEnvelopeRoot_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    scalarEnvelopeRoot p q < 1 := by
  have hpow : q ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq hq1 hp
  have hbase : 0 ≤ (1 + q ^ p) / 2 := by positivity
  have hroot := Real.rpow_lt_rpow hbase (show (1 + q ^ p) / 2 < 1 by linarith)
    (one_div_pos.mpr hp)
  simpa only [Real.one_rpow, scalarEnvelopeRoot] using hroot

theorem scalarEnvelope_denominator_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < 2 * (1 - scalarEnvelopeRoot p q) := by
  have h := scalarEnvelopeRoot_lt_one hp hq hq1
  linarith

theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

theorem normalized_failure_total_lt_one {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) : lpNorm p (x + y + z) < 1 := by
  rw [hlawkaDeficit_eq, tripleGap, hS] at hf
  have hprod := mul_nonneg hK (pairGapSum_nonneg hp x y z)
  linarith

theorem normalized_failure_ratio_lt_envelope {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    K < scalarEnvelope p (lpNorm p (x + y + z)) := by
  have hp0 := zero_lt_one.trans hp
  have hn := failure_ne_zero hp.le hK x y z hf
  have hq0 := lpNorm_nonneg p (x + y + z)
  have hq1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hden := scalarEnvelope_denominator_pos hp0 hq0 hq1
  have hgap : 2 * (1 - scalarEnvelopeRoot p (lpNorm p (x + y + z))) ≤
      pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum, pairGap]
    linarith
  have hgap0 : 0 < pairGapSum (lpNorm p) x y z := hden.trans_le hgap
  have hR : K < (1 - lpNorm p (x + y + z)) / pairGapSum (lpNorm p) x y z := by
    rw [lt_div_iff₀ hgap0]
    rw [hlawkaDeficit_eq, tripleGap, hS] at hf
    linarith
  exact hR.trans_le (div_le_div_of_nonneg_left (by linarith) hden hgap)

/-- The envelope hypothesis at `q` confines the normalized total below `q`. -/
theorem normalized_failure_total_lt_q {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    lpNorm p (x + y + z) < q := by
  have hT1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have henv := normalized_failure_ratio_lt_envelope hp hK x y z hS hf
  by_contra hn
  have hle : q ≤ lpNorm p (x + y + z) := le_of_not_gt hn
  have hm := antitoneOn_scalarEnvelope hp.le
    (show q ∈ Set.Ico 0 1 from ⟨hq0.le, hq1⟩)
    (show lpNorm p (x + y + z) ∈ Set.Ico 0 1 from ⟨lpNorm_nonneg p _, hT1⟩) hle
  linarith

end Deficit

/-- Scaled normalization: singleton norms sum to 3, each at most the total,
and the total is below `3q`. -/
theorem scaled_failure {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    ∃ x y z : Fin 3 → ℝ, hlawkaDeficit p K x y z < 0 ∧
      lpNorm p x + lpNorm p y + lpNorm p z = 3 ∧
      lpNorm p x ≤ lpNorm p (x + y + z) ∧
      lpNorm p y ≤ lpNorm p (x + y + z) ∧
      lpNorm p z ≤ lpNorm p (x + y + z) ∧
      lpNorm p (x + y + z) < 3 * q := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, y, z, hf, hS, hxT, hyT, hzT⟩ := exists_normalized_failure hp0 hK x y z hf
  have hT := normalized_failure_total_lt_q hp hK hq0 hq1 henvelope x y z hS hf
  have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  have hsum : (3 : ℝ) • x + (3 : ℝ) • y + (3 : ℝ) • z = (3 : ℝ) • (x + y + z) := by
    rw [smul_add, smul_add]
  refine ⟨(3 : ℝ) • x, (3 : ℝ) • y, (3 : ℝ) • z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlawkaDeficit_smul hp0, h3]
    linarith
  · rw [lpNorm_smul hp0, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, h3]
    linarith


end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
theorem orient_add (e : Equiv.Perm (Fin 3)) (s x y : Fin 3 → ℝ) :
    orient e s (x + y) = orient e s x + orient e s y := by
  ext i
  exact mul_add _ _ _
theorem lpNorm_orient (p : ℝ) (e : Equiv.Perm (Fin 3)) (s x : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) : lpNorm p (orient e s x) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ e) := by simp [lpNorm, orient, hs, Real.norm_eq_abs]
    _ = _ := lpNorm_comp_equiv p x e
theorem hlawkaDeficit_orient (p K : ℝ) (e : Equiv.Perm (Fin 3)) (s x y z : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) :
    hlawkaDeficit p K (orient e s x) (orient e s y) (orient e s z) =
      hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← orient_add, lpNorm_orient p e s _ hs]
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
theorem norm_le_three_root_max {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (i : Fin 3) (hi : ∀ j, |x j| ≤ |x i|) :
    lpNorm p x ≤ (3 : ℝ) ^ (1 / p) * |x i| := by
  have hsum : (∑ j, |x j| ^ p) ≤ 3 * |x i| ^ p := by
    calc
      _ ≤ ∑ _ : Fin 3, |x i| ^ p :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hi j) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  simpa only [lpNorm, Real.norm_eq_abs] using h
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem exists_raw_failure {p q k : ℝ} (hp : 1 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hk : 1 ≤ k)
    (hlinear : k < cyclicConstant p) (henvelope : scalarEnvelope p q < cyclicConstant p)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    ∃ X : Fin 3 → Fin 3 → ℝ, RawFrame p k (3*q) X ∧
      tripleDeficit p (cyclicConstant p) X < 0 := by
  obtain ⟨x,y,z,hf,hS,hxT,hyT,hzT,hTq⟩ :=
    Failure.scaled_failure hp (by linarith) hq0 (by linarith) henvelope x y z hf
  have hG0 := pairGapSum_nonneg hp.le x y z
  have hG : k*pairGapSum (lpNorm p) x y z+lpNorm p (x+y+z) < 3 := by
    have h := hf
    rw [hlawkaDeficit_eq,tripleGap,hS] at h
    have hmul := mul_le_mul_of_nonneg_right hlinear.le hG0
    linarith
  have hfail : lpNorm p (x+y+z)-k*(lpNorm p (y+z)+lpNorm p (x+z)+lpNorm p (x+y)) ≤ 3-6*k := by
    dsimp only [pairGapSum,pairGap] at hG
    nlinarith only [hG,congrArg (fun s : ℝ => k*s) hS]
  refine ⟨![x,y,z],?_,?_⟩
  · constructor
    · simpa [Fin.sum_univ_three] using hS
    · intro i
      fin_cases i
      · simpa [total_eq] using hxT
      · simpa [total_eq] using hyT
      · simpa [total_eq] using hzT
    · simp [total_eq]
      linarith only [hxT,hyT,hzT,hS]
    · simpa [total_eq] using hTq.le
    · simpa [total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using hfail
  · exact hf

theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩

def transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun j h => signValue (s h)*X (r j) (c h)

theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)


def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide

theorem normalize_repeated_main (d : Fin 3 → Fin 3) (hd : ¬ Function.Injective d) :
    ∃ ri ci : Fin 6,
      (permutation3 ci).symm (d (permutation3 ri 0)) = 0 ∧
      (permutation3 ci).symm (d (permutation3 ri 1)) = 0 ∧
      ((permutation3 ci).symm (d (permutation3 ri 2)) = 0 ∨
        (permutation3 ci).symm (d (permutation3 ri 2)) = 1) := by
  revert d
  decide


end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem chart_maximal {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (i h : Fin 3) :
    |pair X i h| ≤ signedPair X signs i (orders i 0) := by
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  obtain ⟨h0,h1,h2⟩ := hX.ordered i
  rw [← abs_signedPair X signs i (orders i j)]
  fin_cases j
  · change |signedPair X signs i (orders i 0)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg ((h0.trans h1).trans h2)]
  · change |signedPair X signs i (orders i 1)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2
  · change |signedPair X signs i (orders i 2)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg h0]
    exact h1.trans h2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_chart_nonnegative {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true)) :
    ∀ i h, 0 ≤ pair X i h := by
  intro i h
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hh.1.trans hh.2.1).trans hh.2.2
  · exact hh.1.trans hh.2.1
  · exact hh.1

theorem positive_chart_tailratio {p k A d rho : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hm : ∀ i, orders i 0=i)
    (hbig : ∀ i, pair X i (orders i 1) ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  rw [abs_of_nonneg (positive_chart_nonnegative hX i h)]
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hih (hm i).symm).elim
  · exact hbig i
  · exact hh.2.1.trans (hbig i)

theorem positive_chart_frame {p k k' A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hfine : RawFrame p k' A X) (hm : ∀ i, orders i 0=i) :
    Frame p k' A d X := by
  refine ⟨hfine.sum,hfine.row_total,hfine.total_one,hfine.total_cap,?_,?_,hfine.linear_failure⟩
  · intro i
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using hX.main i
  · intro i h
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using chart_maximal hX i h

theorem positive_tailratio_transform_back {rho : ℝ} (r : Equiv.Perm (Fin 3))
    (X : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i h, i ≠ h → |pair (transform r r (fun _ => true) X) i h| ≤
      rho*pair (transform r r (fun _ => true) X) i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  have hne : r.symm i ≠ r.symm h := fun he => hih (r.symm.injective he)
  have hh := hh (r.symm i) (r.symm h) hne
  simpa only [pair_transform,signValue,Bool.true_eq,if_true,one_mul,r.apply_symm_apply] using hh

theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem first_main_root {p : ℝ} (hp : 4 ≤ p) :
    (37991/50000:ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hcap : (3:ℝ)^(1/4:ℝ) ≤ (50000/37991:ℝ) := by
    have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := (50000/37991:ℝ))
      (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hp)
  nlinarith only [hcap,hmono]

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4
abbrev Matrix3 := Fin 3 → Fin 3 → ℝ
noncomputable section
theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]

theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

theorem signed_chart_pair_norm {p k A d : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (h : OrderedChart p k A d X orders signs) (j : Fin 3) :
    lpNorm p ![signedPair X signs j (orders j 0),signedPair X signs j (orders j 1),
      signedPair X signs j (orders j 2)] = lpNorm p (pair X j) := by
  let A0 := signedPair X signs j (orders j 0)
  let A1 := signedPair X signs j (orders j 1)
  let A2 := signedPair X signs j (orders j 2)
  change lpNorm p ![A0,A1,A2] = _
  have h01 : orders j 0 ≠ orders j 1 := fun e => (by decide : (0:Fin 3) ≠ 1) ((h.permutation j).1 e)
  have h02 : orders j 0 ≠ orders j 2 := fun e => (by decide : (0:Fin 3) ≠ 2) ((h.permutation j).1 e)
  have h12 : orders j 1 ≠ orders j 2 := fun e => (by decide : (1:Fin 3) ≠ 2) ((h.permutation j).1 e)
  rw [lpNorm_eq3 p (pair X j) h01 h02 h12]
  simp [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,A0,A1,A2,abs_signedPair]

theorem lpNorm_affine_rectangle {p a l u l' u' c b b' : ℝ} (ha : 1 ≤ a) (hap : a ≤ p)
    (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    {x y : ℝ} (hxL : l ≤ x) (hxU : x ≤ u) (hyL : l' ≤ y) (hyU : y ≤ u') :
    lpNorm p ![1,x,y] ≤ c+b*x+b'*y := by
  apply (lpNorm_antitone_exponent_three ha hap _).trans
  have hconv := convexOn_lpNorm (ι := Fin 3) (E := ℝ) ha
  have interpolate {f g : Fin 3 → ℝ} {r s rBound sBound : ℝ}
      (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1)
      (hf : lpNorm a f ≤ rBound) (hg : lpNorm a g ≤ sBound) :
      lpNorm a (r • f+s • g) ≤ r*rBound+s*sBound := by
    have hh := hconv.2 (Set.mem_univ f) (Set.mem_univ g) hr hs hrs
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hf hr) (mul_le_mul_of_nonneg_left hg hs))
  let t := (x-l)/(u-l)
  let s := (y-l')/(u'-l')
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxL) (sub_pos.mpr hlu).le
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hyL) (sub_pos.mpr hlu').le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlu)).mpr (by linarith only [hxU])
  have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlu')).mpr (by linarith only [hyU])
  have htt : (1-t)*l+t*u=x := by
    dsimp [t]; field_simp [sub_ne_zero.mpr hlu.ne']; ring
  have hss : (1-s)*l'+s*u'=y := by
    dsimp [s]; field_simp [sub_ne_zero.mpr hlu'.ne']; ring
  have hY (z : ℝ) : (1-s) • ![1,z,l']+s • ![1,z,u'] = ![1,z,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, hss] <;> ring
  have hX : (1-t) • ![1,l,y]+t • ![1,u,y] = ![1,x,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, htt] <;> ring
  have hL : lpNorm a ![1,l,y] ≤ c+b*l+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hll hluC
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have hU : lpNorm a ![1,u,y] ≤ c+b*u+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hul huu
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have h := interpolate (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1) hL hU
  rw [hX] at h
  calc
    _ ≤ _ := h
    _ = _ := by rw [← htt]; ring

theorem chart_rectangle_cap {p k A d a l u l' u' c b b' : ℝ}
    (ha : 1 ≤ a) (hap : a ≤ p) (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hm : 0 < signedPair X signs i (orders i 0))
    (hZ : l*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hZZ : signedPair X signs i (orders i 1) ≤ u*signedPair X signs i (orders i 0))
    (hW : l'*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hWW : signedPair X signs i (orders i 2) ≤ u'*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ c*signedPair X signs i (orders i 0)+
      b*signedPair X signs i (orders i 1)+b'*signedPair X signs i (orders i 2) := by
  let M := signedPair X signs i (orders i 0)
  let U := signedPair X signs i (orders i 1)
  let V := signedPair X signs i (orders i 2)
  have hM : 0 < M := hm
  have h : lpNorm p ![1,U/M,V/M] ≤ c+b*(U/M)+b'*(V/M) :=
    lpNorm_affine_rectangle ha hap hlu hlu' hll hluC hul huu
      ((le_div_iff₀ hM).mpr hZ) ((div_le_iff₀ hM).mpr hZZ)
      ((le_div_iff₀ hM).mpr hW) ((div_le_iff₀ hM).mpr hWW)
  have hs : M • ![1,U/M,V/M] = ![M,U,V] := by
    ext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, hM.ne']
  change lpNorm p (pair X i) ≤ c*M+b*U+b'*V
  rw [← signed_chart_pair_norm hx i]
  change lpNorm p ![M,U,V] ≤ c*M+b*U+b'*V
  rw [← hs, lpNorm_smul (by linarith only [ha,hap] : 0 < p), abs_of_pos hM]
  calc
    _ ≤ M*(c+b*(U/M)+b'*(V/M)) := mul_le_mul_of_nonneg_left h hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring

end
end HlawkaSchatten.DiagonalCutoff4

end

section

open scoped BigOperators
open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure SupportCertificate (n : ℕ) where
  weights : Fin 3 → ℚ
  cells : Fin 3 → MantissaCell n
  powers : Fin 3 → ℚ

def SupportCertificate.Valid {n : ℕ} (s : SupportCertificate n) (grid : PowerGrid n)
    (q : ℚ) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    ((s.weights i = 0 ∧ s.powers i = 0) ∨
      ((s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0 ∧
        supportPowerUpper grid (s.cells i) q ≤ s.powers i))) ∧
  (∑ i,s.powers i) ≤ 1

instance {n : ℕ} (s : SupportCertificate n) (grid : PowerGrid n) (q : ℚ) :
    Decidable (s.Valid grid q) := by
  unfold SupportCertificate.Valid
  infer_instance

theorem SupportCertificate.sound {n : ℕ} {grid : PowerGrid n} {b q : ℚ}
    (hn : 0<n) (hb : 1<b) (hq : 1<q) (hq₂ : q≤2) (hCoeff : b/(b-1)=q)
    (hg : grid.Valid q q) (s : SupportCertificate n) (hs : s.Valid grid q)
    {p : ℝ} (hp : 1<p) (hpb : p≤b) (x : Fin 3 → ℝ) :
    (∑ i,(s.weights i:ℝ)*x i)≤lpNorm p x := by
  have hb' : (1:ℝ)<b := by exact_mod_cast hb
  have hq' : (0:ℝ)<q := by exact_mod_cast zero_lt_one.trans hq
  have hord : (b:ℝ)/((b:ℝ)-1)=(q:ℝ) := by exact_mod_cast hCoeff
  apply DiagonalCutoff12.norm_support_interval hp hb' hpb (fun i => (s.weights i:ℝ)) x
  · intro i
    exact_mod_cast (hs.1 i).1
  rw [hord]
  have H (i : Fin 3) : |(s.weights i:ℝ)|^(q:ℝ)≤(s.powers i:ℝ) := by
    rcases (hs.1 i).2 with hz | h
    · simp only [hz.1,hz.2,Rat.cast_zero,abs_zero,Real.zero_rpow hq'.ne']
      exact le_rfl
    · have U := supportPowerUpper_sound hn hq hq₂ hg (s.cells i) h.1 h.2.1
      rw [Rat.cast_abs] at U
      exact U.trans (by exact_mod_cast h.2.2)
  exact (Finset.sum_le_sum fun i _ => H i).trans (by exact_mod_cast hs.2)

def packedSupportCertificate {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (q : ℚ)
    (coefficients : Fin 3 → ℤ) : SupportCertificate n :=
  let w (i : Fin 3) := (coefficients i:ℚ)/100000000
  let c (i : Fin 3) := mantissaCell n hn |w i|
  ⟨w,c,fun i => if w i=0 then 0 else supportPowerUpper grid (c i) q⟩


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

abbrev FrameForm := Fin 16 → ℚ

noncomputable def dotForm (f : FrameForm) (z : Fin 16 → ℝ) : ℝ := ∑ i,(f i:ℝ)*z i

def unitForm (i : Fin 16) : FrameForm := fun j => if j=i then 1 else 0

def coordinateIndex (i j : Fin 3) : Fin 16 := ⟨3*i.val+j.val,by omega⟩
def rowIndex (i : Fin 3) : Fin 16 := ⟨9+i.val,by omega⟩
def pairIndex (i : Fin 3) : Fin 16 := ⟨12+i.val,by omega⟩

def coordForm (i j : Fin 3) : FrameForm := unitForm (coordinateIndex i j)
def rowForm (i : Fin 3) : FrameForm := unitForm (rowIndex i)
def pairNormForm (i : Fin 3) : FrameForm := unitForm (pairIndex i)
def totalNormForm : FrameForm := unitForm 15
def totalForm (j : Fin 3) : FrameForm := coordForm 0 j + coordForm 1 j + coordForm 2 j
def pairCoordForm (i j : Fin 3) : FrameForm := totalForm j-coordForm i j
def signedPairForm (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) : FrameForm :=
  fun k => (if s i j then 1 else -1)*pairCoordForm i j k

noncomputable def chartPoint (p : ℝ) (X : Matrix3) : Fin 16 → ℝ := ![
  X 0 0, X 0 1, X 0 2, X 1 0, X 1 1, X 1 2, X 2 0, X 2 1, X 2 2,
  lpNorm p (X 0), lpNorm p (X 1), lpNorm p (X 2),
  lpNorm p (pair X 0), lpNorm p (pair X 1), lpNorm p (pair X 2), lpNorm p (total X)]

@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_zero (z : Fin 16 → ℝ) : dotForm 0 z=0 := by simp [dotForm]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl

@[simp] theorem dot_totalNorm (p : ℝ) (X : Matrix3) :
    dotForm totalNormForm (chartPoint p X)=lpNorm p (total X) := by
  rw [totalNormForm,dot_unit]; rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

@[simp] theorem dot_signedPair (p : ℝ) (X : Matrix3) (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) :
    dotForm (signedPairForm s i j) (chartPoint p X)=signedPair X s i j := by
  unfold signedPairForm
  rw [dot_mul_const,dot_pairCoord]
  cases h : s i j <;> simp [h,signedPair,signValue]

def asRow (c : FrameForm) (bound : ℚ := 0) : Row 16 := ⟨c,bound⟩

@[simp] theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

@[simp] theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

theorem chartPoint_bounded {p k A : ℝ} (hp : 1≤p) {X : Matrix3} (hX : RawFrame p k A X)
    (hA : A≤3) (i : Fin 16) : |chartPoint p X i|≤(3:ℝ) := by
  have H := raw_linear_data_bounds (raw_linear_data hp X hX) hA
  apply abs_le.mpr
  fin_cases i
  · exact H.1 0 0
  · exact H.1 0 1
  · exact H.1 0 2
  · exact H.1 1 0
  · exact H.1 1 1
  · exact H.1 1 2
  · exact H.1 2 0
  · exact H.1 2 1
  · exact H.1 2 2
  · exact H.2.1 0
  · exact H.2.1 1
  · exact H.2.1 2
  · exact H.2.2.1 0
  · exact H.2.2.1 1
  · exact H.2.2.1 2
  · exact H.2.2.2


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure ChartParameters where
  k : ℚ
  A : ℚ
  d : ℚ
  firstTail : ℚ
  secondTail : ℚ

structure ChartFacts (θ : ChartParameters) (p : ℝ) (X : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) : Prop where
  pOne : 1≤p
  ALimit : θ.A≤3
  chart : OrderedChart p θ.k θ.A θ.d X o s
  fullCap : ∀ i,lpNorm p (pair X i)≤signedPair X s i (o i 0)+
    (θ.firstTail:ℝ)*signedPair X s i (o i 1)+(θ.secondTail:ℝ)*signedPair X s i (o i 2)

inductive BaseRule where
  | totalCap | totalOne
  | bound (j : Fin 16) (upper : Bool)
  | rowTotal (i : Fin 3) | pairPlusRow (i : Fin 3) | pairTotal (i : Fin 3) | totalPair (i : Fin 3)
  | reverseTriangle (i : Fin 3) (swap : Bool)
  | pairNonneg (i : Fin 3) | rowNonneg (i : Fin 3)
  | entryBound (i j : Fin 3) (upper : Bool)
  | columnBound (j : Fin 3) (upper : Bool)
  | smallestNonneg (i : Fin 3) | smallestMiddle (i : Fin 3) | middleLargest (i : Fin 3)
  | largestLeNorm (i : Fin 3) | largestGeFraction (i : Fin 3) | fullCap (i : Fin 3)
  | sumRow (positive : Bool)

def cyclicOther (i : Fin 3) (swap : Bool) : Fin 3 :=
  if swap then ![2,2,1] i else ![1,0,0] i

private theorem cyclicOther_distinct (i : Fin 3) (b : Bool) :
    i≠cyclicOther i b ∧ i≠cyclicOther i (!b) ∧ cyclicOther i b≠cyclicOther i (!b) := by
  revert i b
  decide

def signedForm (b : Bool) (f : FrameForm) : FrameForm := if b then f else -f

def sumRowForm : FrameForm := rowForm 0+rowForm 1+rowForm 2

def BaseRule.row (θ : ChartParameters) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) :
    BaseRule → Row 16
  | .totalCap => asRow totalNormForm θ.A
  | .totalOne => asRow (-totalNormForm) (-1)
  | .bound j b => asRow (signedForm b (unitForm j)) 3
  | .rowTotal i => asRow (rowForm i-totalNormForm)
  | .pairPlusRow i => asRow (pairNormForm i+rowForm i) 3
  | .pairTotal i => asRow (pairNormForm i-totalNormForm-rowForm i)
  | .totalPair i => asRow (totalNormForm-rowForm i-pairNormForm i)
  | .reverseTriangle i b => asRow (rowForm (cyclicOther i b)-rowForm (cyclicOther i (!b))-pairNormForm i)
  | .pairNonneg i => asRow (-pairNormForm i)
  | .rowNonneg i => asRow (-rowForm i)
  | .entryBound i j b => asRow (signedForm b (coordForm i j)-rowForm i)
  | .columnBound j b => asRow (signedForm b (totalForm j)-totalNormForm)
  | .smallestNonneg i => asRow (-(signedPairForm s i (o i 2)))
  | .smallestMiddle i => asRow (signedPairForm s i (o i 2)-signedPairForm s i (o i 1))
  | .middleLargest i => asRow (signedPairForm s i (o i 1)-signedPairForm s i (o i 0))
  | .largestLeNorm i => asRow (signedPairForm s i (o i 0)-pairNormForm i)
  | .largestGeFraction i => asRow ((fun j => θ.d*pairNormForm i j)-signedPairForm s i (o i 0))
  | .fullCap i => asRow (pairNormForm i-signedPairForm s i (o i 0)-
      (fun j => θ.firstTail*signedPairForm s i (o i 1) j)-
      (fun j => θ.secondTail*signedPairForm s i (o i 2) j))
  | .sumRow b => asRow (signedForm b sumRowForm) (if b then 3 else -3)

theorem BaseRule.sound {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : ChartFacts θ p X o s) (r : BaseRule) : (r.row θ o s).eval (chartPoint p X)≤(r.row θ o s).bound := by
  have f := raw_linear_data h.pOne X h.chart.raw
  have hA : (θ.A:ℝ)≤3 := by exact_mod_cast h.ALimit
  have hAbs := chartPoint_bounded h.pOne h.chart.raw hA
  cases r <;> simp only [BaseRule.row,asRow_eval,asRow_bound,dot_unit,dot_add,dot_sub,dot_neg,
    dot_mul_const,dot_row,dot_pairNorm,dot_totalNorm,dot_coord,dot_total,dot_signedPair,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,Rat.cast_zero]
  · exact f.Tcap
  · linarith only [f.Tone]
  · rename_i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_unit]
    · exact (neg_le_abs _).trans (hAbs j)
    · exact (le_abs_self _).trans (hAbs j)
  · rename_i i; linarith only [f.Ntotal i]
  · rename_i i; linarith only [f.Ptriangle i]
  · rename_i i; linarith only [f.Ptotal i]
  · rename_i i; linarith only [f.Tpair i]
  · rename_i i b
    obtain ⟨h₁,h₂,h₃⟩ := cyclicOther_distinct i b
    linarith only [f.reverse _ _ _ h₁ h₂ h₃]
  · rename_i i; linarith only [f.Pnonneg i]
  · rename_i i; linarith only [f.Nnonneg i]
  · rename_i i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_coord]
    · linarith only [(f.coord i j).1]
    · linarith only [(f.coord i j).2]
  · rename_i j b
    have H : -lpNorm p (total X)≤total X j ∧ total X j≤lpNorm p (total X) := by
      simpa only [total_eq,Pi.add_apply] using f.column j
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_total]
    · linarith only [H.1]
    · linarith only [H.2]
  · rename_i i; linarith only [(h.chart.ordered i).1]
  · rename_i i; linarith only [(h.chart.ordered i).2.1]
  · rename_i i; linarith only [(h.chart.ordered i).2.2]
  · rename_i i
    have N : |signedPair X s i (o i 0)|≤lpNorm p (pair X i) := by
      rw [abs_signedPair]
      simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm h.pOne (pair X i) (o i 0)
    exact sub_nonpos.mpr ((le_abs_self _).trans N)
  · rename_i i; exact sub_nonpos.mpr (h.chart.main i)
  · rename_i i; linarith only [h.fullCap i]
  · rename_i b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,sumRowForm,
      dot_add,dot_row,Rat.cast_ofNat,Rat.cast_neg]
    · linarith only [f.sum]
    · linarith only [f.sum]

def objectiveRow (k L : ℚ) : Row 16 := asRow
  ((fun j => k*(pairNormForm 0+pairNormForm 1+pairNormForm 2) j)-totalNormForm) L

theorem objectiveRow_absurd {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s)
    (L : ℚ) (hl : L<6*θ.k-3)
    (goal : (objectiveRow θ.k L).eval (chartPoint p X)≤(objectiveRow θ.k L).bound) : False := by
  have hL : (L:ℝ)<6*(θ.k:ℝ)-3 := by exact_mod_cast hl
  have f := (raw_linear_data h.pOne X h.chart.raw).failure
  simp only [objectiveRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_add,dot_pairNorm,dot_totalNorm] at goal
  linarith only [goal,f,hL]


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure RatioBounds where
  loM : ℚ
  hiM : ℚ
  loS : ℚ
  hiS : ℚ

abbrev RatioRanges := Fin 3 → RatioBounds

def RatioRanges.Contains (R : RatioRanges) (X : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) : Prop :=
  ∀ i, ((R i).loM:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 1) ∧
    signedPair X s i (o i 1)≤((R i).hiM:ℝ)*signedPair X s i (o i 0) ∧
      ((R i).loS:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 2) ∧
        signedPair X s i (o i 2)≤((R i).hiS:ℝ)*signedPair X s i (o i 0)

def tailRatioRanges (hi : ℚ) : RatioRanges := fun _ => ⟨0,hi,0,hi⟩

theorem RatioRanges.start_contains {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s) :
    (tailRatioRanges 1).Contains X o s := by
  intro i
  have H := h.chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_one,Rat.cast_zero,zero_mul,one_mul] using
    And.intro (H.1.trans H.2.1) (And.intro H.2.2 (And.intro H.1 (H.2.1.trans H.2.2)))

def RatioBounds.cut (r : RatioBounds) (small upper : Bool) : RatioBounds :=
  if small then
    let mid := (r.loS+r.hiS)/2
    if upper then {r with loS := mid} else {r with hiS := mid}
  else
    let mid := (r.loM+r.hiM)/2
    if upper then {r with loM := mid} else {r with hiM := mid}

def RatioRanges.bisect (R : RatioRanges) (i : Fin 3) (small upper : Bool) : RatioRanges :=
  Function.update R i ((R i).cut small upper)

theorem RatioRanges.covers_bisection (R : RatioRanges) {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : R.Contains X o s) (i : Fin 3) (small : Bool) :
    (R.bisect i small false).Contains X o s ∨ (R.bisect i small true).Contains X o s := by
  rcases h i with ⟨h₀,h₁,h₂,h₃⟩
  cases small
  · by_cases H : signedPair X s i (o i 1)≤↑(((R i).loM+(R i).hiM)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro H (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro (lt_of_not_ge H).le (And.intro h₁ (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
  · by_cases H : signedPair X s i (o i 2)≤↑(((R i).loS+(R i).hiS)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro h₁ (And.intro h₂ H))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro h₀ (And.intro h₁ (And.intro (lt_of_not_ge H).le h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k

structure AffineCap where
  constant : ℚ
  middle : ℚ
  small : ℚ

def ratioRow (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) (R : RatioRanges) (i : Fin 3)
    (small upper : Bool) : Row 16 :=
  let U := signedPairForm s i (o i (if small then 2 else 1))
  let M := signedPairForm s i (o i 0)
  let c := if small then (if upper then (R i).hiS else (R i).loS)
    else if upper then (R i).hiM else (R i).loM
  asRow (if upper then U-(fun j => c*M j) else (fun j => c*M j)-U)

theorem ratioRow_sound {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} {R : RatioRanges}
    {X : Matrix3} (hj : R.Contains X o s) (p : ℝ) (i : Fin 3) (small upper : Bool) :
    (ratioRow o s R i small upper).eval (chartPoint p X)≤(ratioRow o s R i small upper).bound := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hj i
  cases small <;> cases upper <;> simp only [ratioRow,Bool.false_eq_true,if_false,if_true,asRow_eval,
    asRow_bound,dot_sub,dot_mul_const,dot_signedPair,Rat.cast_zero] <;> linarith only [h₀,h₁,h₂,h₃]

def capRow (cap : AffineCap) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) (i : Fin 3) : Row 16 :=
  asRow (pairNormForm i-(fun j => cap.constant*signedPairForm s i (o i 0) j)-
    (fun j => cap.middle*signedPairForm s i (o i 1) j)-(fun j => cap.small*signedPairForm s i (o i 2) j))

theorem capRow_sound (cap : AffineCap) {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {X : Matrix3} {p : ℝ} (i : Fin 3) (bound : lpNorm p (pair X i) ≤
      (cap.constant:ℝ)*signedPair X s i (o i 0)+(cap.middle:ℝ)*signedPair X s i (o i 1)+
        (cap.small:ℝ)*signedPair X s i (o i 2)) :
    (capRow cap o s i).eval (chartPoint p X)≤(capRow cap o s i).bound := by
  simp only [capRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_signedPair,Rat.cast_zero]
  linarith only [bound]

def lpSupportRow {n : ℕ} (a : SupportCertificate n) (kind : Fin 4) : Row 16 :=
  let i := Fin.ofNat 3 kind.val
  let F (j : Fin 3) := if kind.val=3 then totalForm j else coordForm i j
  let M := if kind.val=3 then totalNormForm else rowForm i
  asRow ((fun k => a.weights 0*F 0 k)+(fun k => a.weights 1*F 1 k)+(fun k => a.weights 2*F 2 k)-M)

theorem lpSupportRow_sound {n : ℕ} {grid : PowerGrid n} {b q : ℚ} (hn : 0<n) (hb : 1<b) (hq : 1<q)
    (hq₂ : q≤2) (hRatio : b/(b-1)=q) (hg : grid.Valid q q)
    (a : SupportCertificate n) (ha : a.Valid grid q) {p : ℝ} (hp : 1<p) (hpb : p≤b) (X : Matrix3)
    (kind : Fin 4) : (lpSupportRow a kind).eval (chartPoint p X)≤(lpSupportRow a kind).bound := by
  simp only [lpSupportRow,asRow_eval,asRow_bound]
  by_cases h : kind.val=3
  · have H := SupportCertificate.sound hn hb hq hq₂ hRatio hg a ha hp hpb (total X)
    simp only [h,if_true,dot_add,dot_sub,dot_mul_const,dot_total,dot_totalNorm,Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]
  · let i := Fin.ofNat 3 kind.val
    have H := SupportCertificate.sound hn hb hq hq₂ hRatio hg a ha hp hpb (X i)
    simp only [h,if_false,dot_add,dot_sub,dot_mul_const,dot_coord,dot_row,Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    dsimp only [i] at H
    linarith only [H]


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000


abbrev PositiveOrdered (p k A d : ℝ) (Y : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) : Prop :=
  OrderedChart p k A d Y o (fun _ _ => true) ∧ ∀ i,o i 0=i

abbrev SmallPairTails (rho : ℝ) (Y : Matrix3) : Prop :=
  ∀ i j : Fin 3, i≠j → pair Y i j≤rho*pair Y i i

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩

structure RectangleCap where
  domain : RatioBounds
  affine : AffineCap

def RectangleCap.Corner (C : RectangleCap) (a : ℝ) (x y : ℚ) : Prop :=
  lpNorm a ![1,(x:ℝ),(y:ℝ)]≤(C.affine.constant:ℝ)+(C.affine.middle:ℝ)*(x:ℝ)+(C.affine.small:ℝ)*(y:ℝ)

def RectangleCap.Valid (C : RectangleCap) (a : ℝ) : Prop :=
  C.domain.loM<C.domain.hiM ∧ C.domain.loS<C.domain.hiS ∧
    C.Corner a C.domain.loM C.domain.loS ∧ C.Corner a C.domain.loM C.domain.hiS ∧
      C.Corner a C.domain.hiM C.domain.loS ∧ C.Corner a C.domain.hiM C.domain.hiS

theorem RectangleCap.sound {C : RectangleCap} {p a : ℝ} (ha : 1≤a) (hpa : a≤p) (hC : C.Valid a)
    {θ : ChartParameters} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hX : ChartFacts θ p X o s) {R : RatioRanges} (hr : R.Contains X o s) (i : Fin 3)
    (he : R i=C.domain) (hm : 0<signedPair X s i (o i 0)) :
    (capRow C.affine o s i).eval (chartPoint p X)≤(capRow C.affine o s i).bound := by
  have B := hr i
  rw [he] at B
  apply capRow_sound C.affine i
  exact chart_rectangle_cap (c:=(C.affine.constant:ℝ)) (b:=(C.affine.middle:ℝ)) (b':=(C.affine.small:ℝ))
    ha hpa (by exact_mod_cast hC.1) (by exact_mod_cast hC.2.1)
    hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1 hC.2.2.2.2.2 X o s hX.chart i hm B.1 B.2.1 B.2.2.1 B.2.2.2

structure NamedSupport (n : ℕ) where
  kind : Fin 4
  witness : SupportCertificate n

def decodeChartSupport {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (q : ℚ) (word index : ℕ) : NamedSupport n :=
  let code := word >>> (86*index)
  let weights (i : Fin 3) : ℤ := (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000
  ⟨Fin.ofNat 4 code,packedSupportCertificate grid hn q weights⟩

inductive ChartRule (numSupports numCaps : ℕ) where
  | base (r : BaseRule)
  | ratio (i : Fin 3) (small upper : Bool)
  | cap (i : Fin 3) (index : Fin numCaps)
  | support (index : Fin numSupports)
  | extra

structure ChartReplay (n ns nc : ℕ) where
  parameters : ChartParameters
  orders : Fin 3 → Fin 3 → Fin 3
  signs : Fin 3 → Fin 3 → Bool
  support : Fin ns → NamedSupport n
  caps : Fin nc → RectangleCap
  extra : Row 16

def ChartRule.row {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartRule ns nc → Row 16
  | .base r => r.row M.parameters M.orders M.signs
  | .ratio i s b => ratioRow M.orders M.signs R i s b
  | .cap i k => capRow (M.caps k).affine M.orders M.signs i
  | .support k => lpSupportRow (M.support k).witness (M.support k).kind
  | .extra => M.extra

def ChartRule.Valid {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartRule ns nc → Prop
  | .cap i k =>
    let a := R i
    let b := (M.caps k).domain
    a.loM=b.loM ∧ a.hiM=b.hiM ∧ a.loS=b.loS ∧ a.hiS=b.hiS
  | _ => True

private theorem eq_ratioBounds {a b : RatioBounds}
    (h : a.loM=b.loM ∧ a.hiM=b.hiM ∧ a.loS=b.loS ∧ a.hiS=b.hiS) : a=b := by
  cases a
  cases b
  simp only [RatioBounds.mk.injEq]
  exact h

instance {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (q : ChartRule ns nc) :
    Decidable (q.Valid M R) := by
  cases q <;> unfold ChartRule.Valid <;> infer_instance

structure ChartReplayFacts {n ns nc : ℕ} (M : ChartReplay n ns nc)
    (p a : ℝ) (b q : ℚ) (grid : PowerGrid n) (X : Matrix3) : Prop where
  chart : ChartFacts M.parameters p X M.orders M.signs
  pGt : 1<p
  exponentLower : 1≤a
  exponentUpper : (1:ℚ)<b
  aLeP : a≤p
  pLeB : p≤b
  qGt : 1<q
  qLeTwo : q≤2
  conjugate : b/(b-1)=q
  gridSize : 0<n
  gridValid : grid.Valid q q
  supportValid : ∀ j, (M.support j).witness.Valid grid q
  capValid : ∀ j,(M.caps j).Valid a
  mainPos : ∀ i,0<signedPair X M.signs i (M.orders i 0)
  extraHolds : M.extra.eval (chartPoint p X)≤M.extra.bound

theorem ChartRule.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (r : ChartRule ns nc) (hv : r.Valid M R) :
    (r.row M R).eval (chartPoint p X)≤(r.row M R).bound := by
  cases r with
  | base t => exact t.sound h.chart
  | ratio i s b => exact ratioRow_sound hR p i s b
  | cap i j =>
      exact RectangleCap.sound h.exponentLower h.aLeP (h.capValid j) h.chart hR i
        (eq_ratioBounds hv) (h.mainPos i)
  | support j =>
      exact lpSupportRow_sound h.gridSize h.exponentUpper h.qGt h.qLeTwo h.conjugate
        h.gridValid (M.support j).witness (h.supportValid j) h.pGt h.pLeB X (M.support j).kind
  | extra => exact h.extraHolds

structure ReplayLeaf (ns nc : ℕ) where
  count : ℕ
  rules : Fin count → ChartRule ns nc
  multipliers : Fin count → ℚ
  lower : ℚ
  objective : Bool

def decodeBaseRule (code : ℕ) : BaseRule :=
  if code=0 then .totalCap
  else if code=1 then .totalOne
  else if code<34 then .bound (Fin.ofNat 16 ((code-2)/2)) (decide (code%2=0))
  else
    let i := Fin.ofNat 3 ((code-34)/26)
    let slot := (code-34)%26
    if slot<8 then
      (![.rowTotal i,.pairPlusRow i,.pairTotal i,.totalPair i,.reverseTriangle i false,
        .reverseTriangle i true,.pairNonneg i,.rowNonneg i] : Fin 8 → BaseRule) (Fin.ofNat 8 slot)
    else if slot<20 then
      let j := Fin.ofNat 3 ((slot-8)/4)
      let c := (slot-8)%4
      if c<2 then .entryBound i j (decide (c=0)) else .columnBound j (decide (c=2))
    else
      (![.smallestNonneg i,.smallestMiddle i,.middleLargest i,.largestLeNorm i,
        .largestGeFraction i,.fullCap i] : Fin 6 → BaseRule) (Fin.ofNat 6 (slot-20))

def decodeChartRule {ns nc : ℕ} (code : ℕ) : ChartRule ns nc :=
  if code<112 then .base (decodeBaseRule code)
  else if code<114 then .base (.sumRow (decide (code=113)))
  else if code<128 then .extra
  else if code<140 then
    let c := code-128
    .ratio (Fin.ofNat 3 (c/4)) (decide (2≤c%4)) (decide (c%2=1))
  else if code<1024 then
    let idx := (code-256)%256
    if h : idx<nc then .cap (Fin.ofNat 3 ((code-256)/256)) ⟨idx,h⟩ else .extra
  else if h : code-1024<ns then .support ⟨code-1024,h⟩ else .extra

def decodeReplayLeaf {ns nc : ℕ} (count word : ℕ) (bound : ℚ) (objective : Bool) : ReplayLeaf ns nc :=
  let code (i : Fin count) := (word >>> (52*i.val)) % (2^52)
  ⟨count,fun i => decodeChartRule (code i%4096),fun i => ((code i/4096:ℕ):ℚ)/100000000,bound,objective⟩

def ReplayLeaf.goal {n ns nc : ℕ} (M : ChartReplay n ns nc) (c : ReplayLeaf ns nc) : Row 16 :=
  if c.objective then objectiveRow M.parameters.k (-c.lower) else asRow 0 (-c.lower)

def ReplayLeaf.Valid {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (c : ReplayLeaf ns nc) : Prop :=
  (if c.objective then 3-6*M.parameters.k<c.lower else 0<c.lower) ∧
  (∀ j, (c.rules j).Valid M R ∧ 0≤c.multipliers j) ∧
  certificateBound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)≤(c.goal M).bound

instance {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (c : ReplayLeaf ns nc) :
    Decidable (c.Valid M R) := by
  unfold ReplayLeaf.Valid
  infer_instance

theorem ReplayLeaf.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (c : ReplayLeaf ns nc) (hc : c.Valid M R) : False := by
  have hA : (M.parameters.A:ℝ)≤3 := by exact_mod_cast h.chart.ALimit
  have H := HlawkaSchatten.LinearCertificate.sound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)
    (chartPoint p X) (fun j => (hc.2.1 j).2) (fun j => (c.rules j).sound h hR (hc.2.1 j).1)
    (by norm_num; exact chartPoint_bounded h.chart.pOne h.chart.chart.raw hA) hc.2.2
  by_cases ho : c.objective = true
  · have hb : 3-6*M.parameters.k<c.lower := by simpa only [ho,if_true] using hc.1
    exact objectiveRow_absurd h.chart (-c.lower) (by linarith only [hb]) (by simpa only [ReplayLeaf.goal,ho,if_true] using H)
  · have hb : 0<c.lower := by simpa only [ho,Bool.false_eq_true,if_false] using hc.1
    have hB : (0:ℝ)<c.lower := by exact_mod_cast hb
    simp only [ReplayLeaf.goal,ho,Bool.false_eq_true,if_false,asRow_eval,dot_zero,asRow_bound,Rat.cast_neg] at H
    linarith only [H,hB]

inductive ChartTree (ns nc : ℕ) where
  | split (i : Fin 3) (small : Bool) (left right : ChartTree ns nc)
  | order (i : Fin 3)
  | leaf (l : ReplayLeaf ns nc)

def ChartTree.Valid {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartTree ns nc → Prop
  | .split i s u v => u.Valid M (R.bisect i s false) ∧ v.Valid M (R.bisect i s true)
  | .order i => (R i).hiM<(R i).loS
  | .leaf l => l.Valid M R

def ChartTree.decideValid {n ns nc : ℕ} (M : ChartReplay n ns nc) (t : ChartTree ns nc)
    (R : RatioRanges) : Decidable (t.Valid M R) :=
  match t with
  | .split i s u v =>
    let _ := u.decideValid M (R.bisect i s false)
    let _ := v.decideValid M (R.bisect i s true)
    inferInstanceAs <| Decidable (u.Valid M (R.bisect i s false) ∧ v.Valid M (R.bisect i s true))
  | .order i => inferInstanceAs <| Decidable ((R i).hiM<(R i).loS)
  | .leaf l => inferInstanceAs <| Decidable (l.Valid M R)

instance {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (t : ChartTree ns nc) :
    Decidable (t.Valid M R) := t.decideValid M R

theorem ChartTree.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (t : ChartTree ns nc) (ht : t.Valid M R) : False := by
  induction t generalizing R with
  | split i s u v left right =>
    rcases R.covers_bisection hR i s with a | b
    · exact left a ht.1
    · exact right b ht.2
  | order i =>
    have hr : ((R i).hiM:ℝ)<(R i).loS := by exact_mod_cast ht
    have hin := hR i
    have H := (hin.2.2.1.trans (h.chart.chart.ordered i).2.1).trans hin.2.1
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hr (h.mainPos i))
  | leaf l => exact l.sound h hR ht

private def listBound {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ) (goal : Row 16) : ℚ :=
  (List.ofFn fun i => weights i*(rows i).bound).sum +
    3*(List.ofFn fun j => |goal.coefficient j-(List.ofFn fun i => weights i*(rows i).coefficient j).sum|).sum

private theorem listBound_eq {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ) (goal : Row 16) :
    listBound rows weights goal=certificateBound rows weights 3 goal := by
  simp only [listBound,certificateBound,combined,List.sum_ofFn]

def ReplayLeaf.check {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (l : ReplayLeaf ns nc) : Bool :=
  (if l.objective then decide (3-6*M.parameters.k<l.lower) else decide (0<l.lower)) &&
  (List.finRange l.count).all (fun j => decide ((l.rules j).Valid M R) && decide (0≤l.multipliers j)) &&
  decide (listBound (fun j => (l.rules j).row M R) l.multipliers (l.goal M)≤(l.goal M).bound)

theorem ReplayLeaf.valid_of_check {n ns nc : ℕ} {M : ChartReplay n ns nc} {R : RatioRanges}
    (l : ReplayLeaf ns nc) (h : l.check M R=true) : l.Valid M R := by
  simp only [ReplayLeaf.check,Bool.and_eq_true] at h
  refine ⟨?_,?_,?_⟩
  · by_cases ho : l.objective=true
    · simp only [ho,if_true] at h ⊢
      exact of_decide_eq_true h.1.1
    · simp only [ho,Bool.false_eq_true,if_false] at h ⊢
      exact of_decide_eq_true h.1.1
  · intro j
    have hj := List.all_eq_true.mp h.1.2 j (by simp)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1,of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2⟩
  · rw [← listBound_eq]
    exact of_decide_eq_true h.2

def ChartTree.check {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartTree ns nc → Bool
  | .split i s u v => u.check M (R.bisect i s false) && v.check M (R.bisect i s true)
  | .order i => decide ((R i).hiM<(R i).loS)
  | .leaf l => l.check M R

theorem ChartTree.valid_of_check {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {R : RatioRanges} (t : ChartTree ns nc) (ht : t.check M R=true) : t.Valid M R := by
  induction t generalizing R with
  | split i s u v left right =>
    exact ⟨left (Bool.and_eq_true_iff.mp ht).1,right (Bool.and_eq_true_iff.mp ht).2⟩
  | order i => exact of_decide_eq_true ht
  | leaf l => exact l.valid_of_check ht


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def upperPowerCheck (x a y : ℚ) : Prop :=
  if x=0 then 0≤y else
    let X := logWitnessFor x
    let Y := logWitnessFor y
    X.Valid x ∧ Y.Valid y ∧ a*(X.bounds.2:ℚ)≤(Y.bounds.1:ℚ)

private instance (x a y : ℚ) : Decidable (upperPowerCheck x a y) := by
  unfold upperPowerCheck
  split <;> infer_instance

private theorem upperPowerCheck_sound {x a y : ℚ} (H : upperPowerCheck x a y) (ha : 0<a) :
    (x:ℝ)^(a:ℝ)≤(y:ℝ) := by
  by_cases hx : x=0
  · subst x
    have hA : (0:ℝ)<a := by exact_mod_cast ha
    have h : 0≤y := by simpa only [upperPowerCheck,if_true] using H
    rw [Rat.cast_zero,Real.zero_rpow hA.ne']
    exact_mod_cast h
  · unfold upperPowerCheck at H
    rw [if_neg hx] at H
    exact rational_rpow_upper (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2

private def lowerPowerCheck (x a y : ℚ) : Prop :=
  let X := logWitnessFor x
  let Y := logWitnessFor y
  X.Valid x ∧ Y.Valid y ∧ (Y.bounds.2:ℚ)≤a*(X.bounds.1:ℚ)

private instance (x a y : ℚ) : Decidable (lowerPowerCheck x a y) := by
  unfold lowerPowerCheck
  infer_instance

private theorem lowerPowerCheck_sound {x a y : ℚ} (H : lowerPowerCheck x a y) (ha : 0<a) :
    (y:ℝ)≤(x:ℝ)^(a:ℝ) :=
  rational_rpow_lower (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2

structure VertexPowerData where
  upperX : ℚ
  upperY : ℚ

def VertexPowerData.Valid (c : VertexPowerData) (p x y r : ℚ) : Prop :=
  0 < p ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 < r ∧ upperPowerCheck x p c.upperX ∧
    upperPowerCheck y p c.upperY ∧ lowerPowerCheck r p (1+c.upperX+c.upperY)

instance (c : VertexPowerData) (p x y r : ℚ) : Decidable (c.Valid p x y r) := by
  unfold VertexPowerData.Valid
  infer_instance

theorem VertexPowerData.sound {c : VertexPowerData} {p x y r : ℚ} (H : c.Valid p x y r) :
    lpNorm (p:ℝ) ![1,(x:ℝ),(y:ℝ)]≤(r:ℝ) := by
  have hp : (0:ℝ)<p := by exact_mod_cast H.1
  have hx : (0:ℝ)≤x := by exact_mod_cast H.2.1
  have hy : (0:ℝ)≤y := by exact_mod_cast H.2.2.1
  have hr : (0:ℝ)<r := by exact_mod_cast H.2.2.2.1
  have hX := upperPowerCheck_sound H.2.2.2.2.1 H.1
  have hY := upperPowerCheck_sound H.2.2.2.2.2.1 H.1
  have hR := lowerPowerCheck_sound H.2.2.2.2.2.2 H.1
  have hS : (1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ)≤(r:ℝ)^(p:ℝ) := by
    push_cast at hR
    linarith only [hX,hY,hR]
  have hB := Real.rpow_le_rpow (by positivity : 0≤(1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ))
    hS (one_div_nonneg.mpr hp.le)
  rw [one_div,Real.rpow_rpow_inv hr.le hp.ne'] at hB
  unfold lpNorm
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  change (|(1:ℝ)|^(p:ℝ)+|(x:ℝ)|^(p:ℝ)+|(y:ℝ)|^(p:ℝ))^(1/(p:ℝ)) ≤ (r:ℝ)
  rw [abs_one,Real.one_rpow,abs_of_nonneg hx,abs_of_nonneg hy,one_div]
  exact hB

def RectangleCap.value (C : RectangleCap) (x y : ℚ) : ℚ :=
  C.affine.constant+C.affine.middle*x+C.affine.small*y

def RectanglePowerData.Valid (caps : Fin 4 → VertexPowerData) (C : RectangleCap) (p : ℚ) : Prop :=
  let l := C.domain.loM
  let u := C.domain.hiM
  let v := C.domain.loS
  let w := C.domain.hiS
  l<u ∧ v<w ∧ (caps 0).Valid p l v (C.value l v) ∧ (caps 1).Valid p l w (C.value l w) ∧
    (caps 2).Valid p u v (C.value u v) ∧ (caps 3).Valid p u w (C.value u w)

instance (caps : Fin 4 → VertexPowerData) (C : RectangleCap) (p : ℚ) :
    Decidable (RectanglePowerData.Valid caps C p) := by
  unfold RectanglePowerData.Valid
  infer_instance

theorem RectanglePowerData.sound {caps : Fin 4 → VertexPowerData} {C : RectangleCap} {p : ℚ}
    (h : RectanglePowerData.Valid caps C p) : C.Valid (p:ℝ) := by
  have corner {v : VertexPowerData} {x y : ℚ} (H : v.Valid p x y (C.value x y)) :
      C.Corner (p:ℝ) x y := by
    unfold RectangleCap.Corner
    have hv := VertexPowerData.sound H
    unfold RectangleCap.value at hv
    push_cast at hv
    exact hv
  exact ⟨h.1,h.2.1,corner h.2.2.1,corner h.2.2.2.1,corner h.2.2.2.2.1,corner h.2.2.2.2.2⟩


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false

theorem pilot_ordered_majorant {p a ρ α β M u v : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcorner1 : 1+ρ^a ≤ (1+α*ρ)^a)
    (hcorner2 : 1+2*ρ^a ≤ (1+(α+β)*ρ)^a)
    (hM : 0 ≤ M) (hvu : |v| ≤ |u|) (hu : |u| ≤ ρ*M) :
    (|M|^p+|u|^p+|v|^p)^(1/p) ≤ M+α*|u|+β*|v| := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let A := M-|u|/ρ
  let B := (|u|-|v|)/ρ
  let C := |v|/ρ
  have hA : 0 ≤ A := sub_nonneg.mpr ((div_le_iff₀ hρ).mpr (by simpa [mul_comm] using hu))
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hvu) hρ.le
  have hC : 0 ≤ C := div_nonneg (abs_nonneg v) hρ.le
  let U : Fin 3 → ℝ := ![1,0,0]
  let V : Fin 3 → ℝ := ![1,ρ,0]
  let W : Fin 3 → ℝ := ![1,ρ,ρ]
  have hU : lpNorm p U = 1 := by
    simp [U,lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,Real.zero_rpow hp0.ne']
  have bound (t z : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z)
      (h : 1+ρ^a+t^a ≤ (1+z)^a) : lpNorm p ![1,ρ,t] ≤ 1+z := by
    apply norm_cap_power_sum hp0 ha.le hap (by linarith) ![1,ρ,t]
    · intro i
      fin_cases i <;> simp [abs_of_nonneg hρ.le,abs_of_nonneg ht] <;> linarith
    · simpa [Fin.sum_univ_three,abs_of_nonneg hρ.le,abs_of_nonneg ht] using h
  have hV : lpNorm p V ≤ 1+α*ρ := by
    apply bound 0 (α*ρ) (by norm_num) (by norm_num) (mul_nonneg hα hρ.le)
    simpa [Real.zero_rpow ha.ne'] using hcorner1
  have hW : lpNorm p W ≤ 1+(α+β)*ρ := by
    apply bound ρ ((α+β)*ρ) hρ.le hρ1 (mul_nonneg (add_nonneg hα hβ) hρ.le)
    linarith only [hcorner2]
  have decompose : (![M,|u|,|v|] : Fin 3 → ℝ) = A • U + B • V + C • W := by
    funext i
    fin_cases i <;> simp [A,B,C,U,V,W,Pi.add_apply,smul_eq_mul] <;>
      field_simp [hρ.ne'] <;> ring
  have first : lpNorm p (A • U + B • V) ≤ A+B*(1+α*ρ) := by
    have h := lpNorm_add hp (A • U) (B • V)
    rw [lpNorm_smul hp0,lpNorm_smul hp0,abs_of_nonneg hA,abs_of_nonneg hB,hU,mul_one] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV hB))
  have second : lpNorm p (A • U + B • V + C • W) ≤ A+B*(1+α*ρ)+C*(1+(α+β)*ρ) := by
    have h := lpNorm_add hp (A • U + B • V) (C • W)
    rw [lpNorm_smul hp0,abs_of_nonneg hC] at h
    exact h.trans (add_le_add first (mul_le_mul_of_nonneg_left hW hC))
  have e : lpNorm p (![M,|u|,|v|] : Fin 3 → ℝ) = (|M|^p+|u|^p+|v|^p)^(1/p) := by
    rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ (i:=0) (j:=1) (k:=2)
      (by decide) (by decide) (by decide)]
    simp
  rw [← e,decompose]
  convert second using 1
  dsimp [A,B,C]
  field_simp [hρ.ne'] <;> ring

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff4

theorem pilot_chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := pilot_ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative37d10n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10107214822335, 10107214822338), (10214737912714, 10214737912717), (10322567775939, 10322567775942),
  (10430702935443, 10430702935446), (10539141932915, 10539141932918), (10647883327935, 10647883327938), (10756925697628, 10756925697631),
  (10866267636318, 10866267636321), (10975907755195, 10975907755198), (11085844681995, 11085844681998), (11196077060678, 11196077060681),
  (11306603551125, 11306603551128), (11417422828838, 11417422828841), (11528533584646, 11528533584649), (11639934524424, 11639934524427),
  (11751624368814, 11751624368817), (11863601852954, 11863601852957), (11975865726218, 11975865726221), (12088414751956, 12088414751959),
  (12201247707246, 12201247707249), (12314363382649, 12314363382652), (12427760581968, 12427760581971), (12541438122021, 12541438122024),
  (12655394832411, 12655394832414), (12769629555302, 12769629555305), (12884141145209, 12884141145212), (12998928468781, 12998928468784),
  (13113990404599, 13113990404602), (13229325842970, 13229325842973), (13344933685738, 13344933685741), (13460812846081, 13460812846084),
  (13576962248335, 13576962248338), (13693380827802, 13693380827805), (13810067530572, 13810067530575), (13927021313353, 13927021313356),
  (14044241143292, 14044241143295), (14161725997813, 14161725997816), (14279474864451, 14279474864454), (14397486740690, 14397486740693),
  (14515760633810, 14515760633813), (14634295560731, 14634295560734), (14753090547861, 14753090547864), (14872144630954, 14872144630957),
  (14991456854962, 14991456854965), (15111026273896, 15111026273899), (15230851950688, 15230851950691), (15350932957054, 15350932957057),
  (15471268373367, 15471268373370), (15591857288521, 15591857288524), (15712698799809, 15712698799812), (15833792012797, 15833792012800),
  (15955136041202, 15955136041205), (16076730006775, 16076730006778), (16198573039180, 16198573039183), (16320664275884, 16320664275887),
  (16443002862043, 16443002862046), (16565587950389, 16565587950392), (16688418701129, 16688418701132), (16811494281833, 16811494281836),
  (16934813867332, 16934813867335), (17058376639618, 17058376639621), (17182181787744, 17182181787747), (17306228507724, 17306228507727),
  (17430516002438, 17430516002441), (17555043481540, 17555043481543), (17679810161363, 17679810161366), (17804815264829, 17804815264832),
  (17930058021361, 17930058021364), (18055537666796, 18055537666799), (18181253443295, 18181253443298), (18307204599265, 18307204599268),
  (18433390389274, 18433390389277), (18559810073969, 18559810073972), (18686462919995, 18686462919998), (18813348199922, 18813348199925),
  (18940465192163, 18940465192166), (19067813180902, 19067813180905), (19195391456016, 19195391456019), (19323199313008, 19323199313011),
  (19451236052931, 19451236052934), (19579500982318, 19579500982321), (19707993413114, 19707993413117), (19836712662610, 19836712662613),
  (19965658053374, 19965658053377), (20094828913185, 20094828913188), (20224224574969, 20224224574972), (20353844376739, 20353844376742),
  (20483687661528, 20483687661531), (20613753777329, 20613753777332), (20744042077039, 20744042077042), (20874551918392, 20874551918395),
  (21005282663909, 21005282663912), (21136233680837, 21136233680840), (21267404341089, 21267404341092), (21398794021198, 21398794021201),
  (21530402102252, 21530402102255), (21662227969849, 21662227969852), (21794271014038, 21794271014041), (21926530629272, 21926530629275),
  (22059006214353, 22059006214356), (22191697172386, 22191697172389), (22324602910725, 22324602910728), (22457722840927, 22457722840930),
  (22591056378704, 22591056378707), (22724602943875, 22724602943878), (22858361960321, 22858361960324), (22992332855937, 22992332855940),
  (23126515062591, 23126515062594), (23260908016075, 23260908016078), (23395511156064, 23395511156067), (23530323926072, 23530323926075),
  (23665345773413, 23665345773416), (23800576149154, 23800576149157), (23936014508078, 23936014508081), (24071660308642, 24071660308645),
  (24207513012937, 24207513012940), (24343572086652, 24343572086655), (24479836999028, 24479836999031), (24616307222830, 24616307222833),
  (24752982234299, 24752982234302), (24889861513125, 24889861513128), (25026944542403, 25026944542406), (25164230808601, 25164230808604),
  (25301719801522, 25301719801525), (25439411014274, 25439411014277), (25577303943229, 25577303943232), (25715398087994, 25715398087997),
  (25853692951377, 25853692951380)
]

def supportGridRelative37d10n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative37d10n128[i.val]!⟩

theorem supportGridValidRelative37d10n128 : supportGridRelative37d10n128.Valid (37/27:ℚ) (37/27:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (147/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1037858464013/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (281719760673/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6037858464013/5000000000000 : ℝ) ^ (147/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6037858464013/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(147/40:ℚ)) ⟨6037858464013, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13484315731391/10000000000000 : ℝ) ^ (147/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13484315731391/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(147/40:ℚ)) ⟨13484315731391, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (147/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1437534199/1073100000:ℚ),(7128455571/3577000000:ℚ),(148017/200000:ℚ),(1037858464013/5000000000000:ℚ),(281719760673/2000000000000:ℚ)⟩
private def cap_relativeHlawka350Band3Tail0090_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006371/10000000000000:ℚ),(8321/1250000:ℚ),(8321/1250000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_0_valid : cap_relativeHlawka350Band3Tail0090_0.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_0) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩,⟨(61295632649/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(61295632649/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9826056207229/10000000000000:ℚ),(952929/12500000:ℚ),(132547/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_1_valid : cap_relativeHlawka350Band3Tail0090_1.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_1) (p:=(147/40:ℚ)) (caps:=![⟨(61295632649/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(61295632649/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000007229/10000000000000:ℚ),(1036139/25000000:ℚ),(8321/1250000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_2_valid : cap_relativeHlawka350Band3Tail0090_2.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_2) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9826056207229/10000000000000:ℚ),(4126837/100000000:ℚ),(952929/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_3_valid : cap_relativeHlawka350Band3Tail0090_3.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_3) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9826056207229/10000000000000:ℚ),(132547/20000000:ℚ),(952929/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_4_valid : cap_relativeHlawka350Band3Tail0090_4.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_4) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(61295632649/10000000000000:ℚ),(61295632649/10000000000000:ℚ)⟩,⟨(61295632649/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000007229/10000000000000:ℚ),(8321/1250000:ℚ),(1036139/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_5_valid : cap_relativeHlawka350Band3Tail0090_5.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_5) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(61295632649/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(61295632649/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9826056207229/10000000000000:ℚ),(952929/12500000:ℚ),(4126837/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_6_valid : cap_relativeHlawka350Band3Tail0090_6.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_6) (p:=(147/40:ℚ)) (caps:=![⟨(61295632649/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(61295632649/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4169369364013/5000000000000:ℚ),(18684891/50000000:ℚ),(1965477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_7_valid : cap_relativeHlawka350Band3Tail0090_7.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_7) (p:=(147/40:ℚ)) (caps:=![⟨(782915274141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000007229/10000000000000:ℚ),(1036139/25000000:ℚ),(1036139/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_8_valid : cap_relativeHlawka350Band3Tail0090_8.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_8) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4169369364013/5000000000000:ℚ),(1965477/50000000:ℚ),(18684891/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_9_valid : cap_relativeHlawka350Band3Tail0090_9.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_9) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3403109265953/5000000000000:ℚ),(3597557/10000000:ℚ),(3597557/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_10_valid : cap_relativeHlawka350Band3Tail0090_10.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_10) (p:=(147/40:ℚ)) (caps:=![⟨(782915274141/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4169369365953/5000000000000:ℚ),(9976631/50000000:ℚ),(18684891/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_11_valid : cap_relativeHlawka350Band3Tail0090_11.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_11) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000014013/5000000000000:ℚ),(20757169/100000000:ℚ),(1036139/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_12_valid : cap_relativeHlawka350Band3Tail0090_12.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_12) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(782915274141/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band3Tail0090_13 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000014013/5000000000000:ℚ),(1036139/25000000:ℚ),(20757169/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band3Tail0090_13_valid : cap_relativeHlawka350Band3Tail0090_13.Valid (147/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band3Tail0090_13) (p:=(147/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(782915274141/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka350Band3Tail0090 : ChartReplay 128 332 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative37d10n128 (by decide) (37/27:ℚ) 333989028510014852328721617198921066647990741507498887120028585981100417625327281612930262884447606648615788251591507267240683573479623417525386732435751248085678590294348178351239574432178809293086058581847415154127454124833763722144909707430672728004284874301478992639197961727751111588651183302870939208250075216519224603356060544443411425604718953049892594152207118873098727598066821796063931354285419313987816565756466053334758842224184416885770596763618508169623125113082875864061079398678997798474577007394090222535800518674382989853526316563194950620697343227262083346546191225890438845589671155040533673246827563625240652319299713382710069046510553145479290931070521058546074057347412257373363228695649360741380000099055509592200014107697349180732578632542885011315056443134026240425361126528570880366682811499305312183862490670693660513368881552736485456757997606860258992044071197746261728967494806249425054421652806016403278498907632762945344891489059337253318334824669952847672620979129491271153235006125425147373788907617232314957531058989776140196146902716372092940578095179223498994586134284000823747469188724821103248745172621594674393233086867368451965819570843441495082811085027684224634875394075170010952400013543222544017428059854295480819731644156565069894941332270236612733491703100915221863586384691294459502224563505110021517556699430768420247363197362527433639864878852571658684183155803027614186082931281886795562357505718621721262274032236303183353142648211894314319539887711443775062038992727218346890798302022784227473702504132791352209815130421097652215005204632825284074857513246542616122262948447283576918500267577188666256641155160900275780282418185855985493969379095631417087483903670892175106036166279527505577706462888123105995969061288614489848724041133350831831781393926001860294155378423634642344065177333882550236941340074797889596897100209392458831156014481199137631061098896393734611725748429709882188115916882833763976524639391455252955002133902550480927734141530427466113761843570227759184291608082820871047300022287265866297951560650425892172664958052642549279960351226754153811190981770000016588351836556138111750209058406396727073693664752163706994354435646677123536855890854545723972738638286058239204109454444136328829111875640233753712948852029505964665071760911869502665831818149020035705875930407734843699437031121618515378212398390233661060210038606959183052188097873378440970943915756414694370990378651091004359345871241216522454623671293492898201706699187361276306626123381689254263873907654321246117976496045666372343329258590505776389890886190276012592349984670499309891409021886600078601277267159865346940438889609144418901805525545166321975417748392710658342422243010061145977292177060065836491789562452091649862614423921822751059607514521845022106737404941230345285067308952848443805725123175163145463968380698210167384176747715339960179739596086969598221201349890374734539401908859002850103878552572119553202091838162531005082762063534991249080474994152850737733388863209715397949109622459434452330853346299517788924439007761449613544819944493049283800522399669141813217395974121901152275732029980544552847228942112986853517091479160310361439158729165133817188019745828520728244165991368693949990656023926748330499454211788964844862443856452651411981349622792913060980251347879580349448359950128862706970818709699709333960180061285271545096713595777267078133071645046488333950906611757316784845923167453672045167123518206414980393301213777710684881925630079385639180209749309694889763977810129026983912836597842719011246627827997966360002372421661672147863729115965016246731470415279182240344002022623782642412399936063801057315259997268140851750448165350560986996340177829744357825588034339498598293172694721037960218945824868401734647518140911162051530324377843061900994756117679609538046645559494257744644953131706331299709506342849707402756524258339526199563163803644958554104114221588900971267933534690129983480364825897170279113279616425121339949870096207701185034182917521979017050250641899600535593481022713122838217575910770409857424014829462213598404389318904018120698458985433490103753601321513594453438186397121844394611658763566691099973115165960604497224942941585512534399368200144251654687168006605037822076668199415151232830923586838472569183584919549228869234727208079773789750511571831379332362662904893632189299589184109106736020527869779636675838736796180123172199592262487913592562391317399422992724028114175898996485964868314885424806073785480143811938166830897970442901643372191683551910453941088649751703123362995952145163989115684109899705892934821389989324534323368095942330242611904966939258163081089743407142318728540198290284000330435473815511202650360790246234088728583300702209595520814044020852954221095593612966203284372219556943226636304030963971295467740866168369190944440115352675093862691446307174941501151826522105120967964296250657359649748709697292739215996654174630043865598672007394223891576680418931442588437512624078919034850063163459520185063457199500959164275658038474403133407578712667775663650313226350398309279157850062141173782884388576769491404947659344521153785929536626438605496932799539106862442375938897257757481888249864982827176465744491334806109874695026475168330770160705290619592669713483258768339081622880775045511632009680864572405763645555074808959336131641436222399833946289959226670601091896456453500435020973361953698707573190996988534617723306174711067727448110830521203317080747031464759125522421047804303070271673997514697311707558705373657920561635910987381005176057530585897142321203205377266481531181699052051112654276904248092925040777585464199804931431561732591455765144869552229008590974349442842468549491797617268495637038287686313250532036769199854807120258248058255629238908288102249328275294165410267179753820152142185671359196245964572702471757939670234814922326842485058510746436873629228958987542842485419548619495431697736477775856908135466385422142615406038137379752597913344720906539509197608171961759749305271956871755915764031934939396999094919109470040686893305733344855820724502269533770826169713006999770964779342389265887442529878474231721654439581481398096848973328931220817426967475512761259143405760876131990567698107721514699655871085147770018643047722454954709837310757810746127977142691528215961692618464437259013850275251104171652877438726219607885207373285771499086411474240640061080531204691619903377255990472904590034217063379797234130075366707335482672269667073452087081257829203366134185833007965966447962740110920428369993410229860379261429436600732879682901515077151387319653638035146034249048856767286052929801049755829135565029122620530068738991686256847259939349655691414768418536018857917137252793083654119090671488389181393137193614406049441063959132098591400889587311033263996347806583551727516047059497466375889591004307829336933072801192535304093424273326142581862488651672482596180347939744457953925241621413854094633461869218233184392531209358659297350647978694053717904652898041839646275350709805519157175792155324677353416375003971645288907177034733288440967447204931019843522567758692938874779739337862357651836804114789349225255039589167498511058449160854427054689950840617812574359240633452596752673957297714908111150996685864398779465845934981151195027291813614397822681704464880849258171307306096365188128892977663638275397262175400140115221722773186065210219831073559903385533460293965064489507206753528535960323889620579726313052943244684879740041484496488487308732448335463886508028970618179698560059814581286178234550577405553908594480289049556020299496551509077110890987896651393221619619874594713967572272562274379209653451757476081803400028391485986682588721116124211832220841004133669284061051699435909336400646931680930314155058949379790632625418923329565696895590217656707394175581237585766326953201221890647087575403833575299211786236321162168322964409871746517530535627507285316772310381168332769653003493526997051029192685097750861759161152304543660203481548786674812659461284388400340762385365767386792231800509218664318091656569635254682098247495562085086985118521932432243506885885662016389742198935183406026676674321010242916587945132372015480792192977572234683721915778952545732775408380168125273045143462497749214141263316966622317158814677625097603326031159695814606443052000591357786682630162967535389276292102570183998798726669052156568780620584885255735249880916207812831816349067211674758150710210970256828027077621455502770461682267139758199580658634742584519776413996958892774384875441 j.val
  caps := ![cap_relativeHlawka350Band3Tail0090_0,cap_relativeHlawka350Band3Tail0090_1,cap_relativeHlawka350Band3Tail0090_2,cap_relativeHlawka350Band3Tail0090_3,cap_relativeHlawka350Band3Tail0090_4,cap_relativeHlawka350Band3Tail0090_5,cap_relativeHlawka350Band3Tail0090_6,cap_relativeHlawka350Band3Tail0090_7,cap_relativeHlawka350Band3Tail0090_8,cap_relativeHlawka350Band3Tail0090_9,cap_relativeHlawka350Band3Tail0090_10,cap_relativeHlawka350Band3Tail0090_11,cap_relativeHlawka350Band3Tail0090_12,cap_relativeHlawka350Band3Tail0090_13]
  extra := asRow ((fun j => (1/4:ℚ)*pairCoordForm 0 0 j)-pairCoordForm 0 1)

private def leaf_relativeHlawka350Band3Tail0090_0 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4373846169680964781658994833221662901748295784389322379199709670114401272162413613263909661972935951755757523157408141997883487869459480681907197304090887814723934078351807509648914924876893975819849434096768644430512446360781898474071840690733312 (-112623019662423447727383/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_1 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4360213075562834131170973674785367331879096373442285150319980055654074141496743995256837623398809655320802186105774304493648883449304187636081206008896550152981369871513330416898653761203373935246850081362108573448019219597806795930664739535520000 (-112271976841209105916311/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_2 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4373845388273023556267933161973781147675934749751021675535030097898905029206606643211750288470177876546473081719254575906707031206934878064873329995025412528549006022753668453637107787455997197756234781609575150193563023825274664328573030684577920 (-112623000857505441269961/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_3 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4360208569443705660223476192980988630716667040327453948623443229386763171421648986991991845720113264233748906451269903576980806141206049158300892629791380875315469851076871840854696157429626862793694343312975422631510049838562333194000295336124544 (-112271862511542026597739/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_4 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4367851650752737752494542514848770862999504730961356893216428273502408716235476122012896393971170518792825289144348052417533089406667769777414158122756683026599928165780923522107774569476518181051927827980960522075300428163101528090314655161581824 (-14058583094360197519617/2794531250000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_5 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4349948631079876933310923063468185405712573342816562664872940553102062024677481599254061299067352934129605479995312780941713253127928491639528950773875071791588931323542392268574907740137496735946337625733621787274589391159205415089909099622236416 (-112007675771824887591489/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_6 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4367847144633609282673761718024255199342914773291114005319575319548845163326780627201804501544117777566388835605474055775826360682060953134825145823621858411778987705269056542762208440376037009029237391100011667024530413241137538614899149955379328 (-14058568644465852324483/2794531250000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_7 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4350111137884747007140789214329479260904448381043644524623274664618444858654955090969225642736913341603149074143277786407239745319184543385643469751269721133281612761508645495692126972190040211161569437658123560321308877167263929928419628949373185 (-28002964999085792362257/5589062500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_8 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4368333518983239042969184538613425984894642680462975994225030272522769822872178980484390756997818154767139078835687208102233041108230572822535893718859252368644860371742143243226408431315208916900971951852125054246032791995385048413339058151555330 (-28120268524050492002691/5589062500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_9 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4362666175560055338224850098701980510003454721681934292673582233791520245411902674031061177668139645533805490777251800917990001192638012840325295974396147394409498886865251363302826840071309295388920904703499609155400153945763766431306501650579714 (-56167571207304841413021/11178125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_10 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4361024463522203686288957236676967151245686441198449709595818764187382683148432417903919367934082894067938708464610345241732227680858486273624048835772677998280890116633927224973263073611934005861129749624586458295160319246515573525712275254214912 (-112292871792769887203811/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_11 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4361018446681055274404134608251768704585705543445534513536944666265224762670558698278116070115976986346211541587799161825412451539231157566546961410402374958057412838033729839836432928762719092979257653529224922325854707537008071015143105898340480 (-112292714855276270245239/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_12 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4373225627587805025665412139891662662207177725402448505086382958500662043040341312905412391524729077232313997098102152687232616138892734942224950320815008855681906345575317659898360680762272033764962517442361725655403317409647724698965152935641346 (-112607040563300150082153/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_13 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4366287037631765853760351193601876038143383138933291065865919057102656408939538156706153320134407555699301015007126190573155458137469026870437520041089919581546731491796623834561330395664250586816684873964314757378467402604867976384208660356333826 (-112428376664572522265139/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_14 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4366754840519322915610062128158854772806492599630671701796019986324545084264848016689017746267079547253512672293371277676586221315925322923128555502970307720709167776645236518348866614420755449472306440550547637795582238433119874094171254187536514 (-28110105820982660938941/5589062500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_15 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4343559605328990957230480741219800719673533132897813592845113814931944311581872217112345350205712964468472919696193791541042364718511777680132503591895233438285785785111790436648802427716022599959410083611618168718328363776842248724521886911160450 (-4473726626075413393479/894250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_16 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4366774323623993746543833183285979935307599852092407704338844021776751282223692149951998792568421790716261319985369312668368993812482043151493634680389357363174832824961845558075057795118402951972577826096474061681277048887874549794437390279082114 (-112440926138747900261667/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_17 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4363367697562871378395973680780254459191232163884752517376869014487516511459683265172367108194229757513210970642274682709538725909061930515584914877705756841900890207812786762984978224331781715416598118885610528296988242972663684582902928433782914 (-56176603516137117610293/11178125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_18 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4350352462703967863468019638572965675839264738453568412819608453378994498894201042779494532176375138009804718886226547431965044696261656168702713794942547227564204799805698230518449021354263188895825780331998939134221667712742255289152688530718850 (-28004518689297730710573/5589062500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_19 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4371044118944067147991517863773922072896530124101458084849291668177010434478890678014240614687357487874493699135519172571801792846575550535241288917651491104978898980728708083132442937483239983723329903636443783861423117618093580587243108170244226 (-112550869000235768187639/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_20 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4361555065561314303494748598320093662589203466268159039647102662552697212058913994121854854061672225301205343203651115642859400164795724340554934851909365143753399440769259503223734644555168527322636492964823101784080801844573724481440316115353730 (-56153266176156801132639/11178125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_21 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4339965936253640081610525532510640078787576405047060320372946411711784714062198249175511301535874676807426603627495959352013203491391508885670889386589758651974082068336253180658980705817595009140364048537437406902321314928686723945451292621209863 (-6984414405522624414579/1397265625000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_22 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4324268049791277433909638397710809928159435187286561245426821858471380755188902739659512943899646660095439363499282323919068022451371815429663104679338808701671976854077306560282733422283428577831177353786500576386825456610353499847816671656608008 (-55673212720541061382797/11178125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_23 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3839511735538953579746632708318373114089610974104729965873037422009456057405705331021060867668072249279934786878134176035965178712410813188561823833500850805185963421128907171488108998488235590449393113396205756531535283345176986192966942974816386 (-22215158397253817822091/4471250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_24 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4337350902484038510510857177517833566711199327206766502097043689696523568508373272015251687944632352201044951362763686985315452721326720873612639141488952558269810046395254522375500633931679407111563768042654622445907056333097182124584758328099080 (-111683296719415954028889/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_25 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4017873984759291274678900671053845149513313243024867945993734310140846629616067912723501786307680431843568178155111705760363899023899756166415438066706722477367342794900028837197649540553678045170970810127032722197737840385082406270171210846179458 (-109537075298012781623271/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_26 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4038242450674846674212298827453957237056375427028238722914035064604964596776498011284319694848824044097252260056589189753189533056225747055846242937734923776934544910362463794328386054328001846375819637969544424010489823223193293076476045908705543 (-111864157688757428551743/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_27 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3462395016381304361317188596407386358329235803631577971286922919758817667057925359449343358995350228671153892867310946530801237887064406517633785253925235116076245942865104044965711213613565379096669119994835973252296489835044130982887927965970562 (-54854637219266597829849/11178125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_28 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4236188449909102674987354867069093367617808667330161613053849040368552991900928197623050452414055012419826087899764516679876158295003627575546328381264844005032735205279088894521035584447648154071104987923745882382103343182424849827684461195231496 (-27269610876731028985461/5589062500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_29 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3922041958550157886641203021871769306001512194719727726346200096650916543431922333435403238951148801313771564667283678178860976654876623683196078819484375699609874114760979084252360458581360354498147740334961943142422699584259248304068562455822600 (-54970239956598333440139/11178125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_30 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3664775609870464092717798209390170200196952003013317625733016579196029707693508278358510009939334339984795611134564355695539021521644140693025290811521793204141696156532681488505107534659568623201751804505807591725589419627599444958521823991628039 (-56174978873752252300863/11178125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_31 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3572893184053968520880813879056666576958924497856856632441647896826501531351559759151574786059869887419750207897274178914584948287412600917030293562986741705832021411789876687023813458128029835877954256733880166968720798181603805863241546860265736 (-112405660011699054278601/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_32 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 2814121667025399487677481730180435123849631020667409976623116583683645614046436042974092665836532432295480394329179842186571268731186987160894937608907159823895910177460483658951058894882303402352982100392434015382950013093767174076532046951567488 (-110073889410765564852837/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_33 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4369181268458812232692556437532414869240451433847975700670022313277264110995276012554656706959677959609512449637477206426813138835995743795327237945230278715048477315742637140497756378913748698620817422748561821563032192575318385436101521082876168 (-112502901705763374330771/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_34 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3528502076125914123094949892519337127401761839480249074811912613549549042058825444590027464555150522179418256264530058869800021017840737552980364756013182607517699122440767980601811737451522325747538690019808349621678186794699908129408420145725703 (-894009954894864938643339/178850000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_35 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4049174139398925488959820405552747883484196330834469203529789072559465862106595665332605651955999561778709194480845314430936171009120541872024348186641846715611846780468454409210230534705814669842452116212640859947588709866132660442606255039250696 (-2746005116527167687621/558906250000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_36 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3510072074937404848793694845339299646888514489567532314772592536164527882267112861429089724569774246895192505013897029270914808267576878934311638942445414861016386780515785325300116631455016352306413619685083196047117355688287315386907568042578050 (-6922760580307096993311/1397265625000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_37 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 2206541933453722214869674859886021048987067399212145300451317610338696337996451757529240512223129364317111425194217329285070565811193780169910018808141756749239037018286818316219143544263176225541427172262999536881477138136110797852164616325103879 (-160862105401281122631161/31937500000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_38 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3016269843745868891220634944263337788631113304596885600937445359838984701489734225432018927702387826047619433199526130614328764553333117089543322513620456722769143423917912915988163643191832358417151259655591133205544683385336424100193848435343628 (-879653655838816165647/174658203125000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_39 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 2599942100138051987008001163877680602921923663497848548859953539783925871429954005942196345534032780679006275442693942560712762525420814376440674393120496550628221966066878740777037731735966685047172229808105067513000665670050706046009659424964876 (-3875025604043568440079/798437500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_40 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 2559066129787243475866663947633184063233832060058362203634744685819663696336492726401288319811853348498573652822591034304472589123582220967791275363521474104801707431800716160295826996737664039229785634265982023172979273292831211938286000080093452 (-15513553090981595135319/3193750000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_41 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4326589326268792840606596407328478600067657063974786977072017661575004699594449709660716328512095636973493771503620280725023332242131982362356324295706032331742642989392153607715539927313729992603599961187951628138495742195272518846417945500786818 (-112123287433556996708757/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_42 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 4037085367842222715097842207762862858600062580331447137010743391110129079483174414541134421630731317518158723250178183052424817907509530203170634431396361415951048862823368707392939755528338550828122278044091756974835134547894773242540774616924426 (-10986049207712741723391/2235625000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_43 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3201597042416801203690098606953876886480255826261489865596154458761971511202623290610776467230485298087747657213777434945735815468349569357631546694045144357898089480454524384114247869561297556549053612376473591553075826331256692979775439314288906 (-107712407797839084687351/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_44 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3706562128848399657778754440072635525853901661288020580339521113774627692438186253924074192031523644049593535738088349367698893129891990065279900707159947901691989806247819032708337362189039972279151856492853281508277261699838778761260618994090251 (-56148819983353274460783/11178125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_45 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 1763130512457812322997634712298204440475747501598294926001035473120788841928649372526984519429772198541944550120621091324646354337338071504688189393761059925611008063189692301628881466900817868241322354530426511798082295043775529063466754221580418 (-15307520016286048195941/3193750000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_46 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3900139953502766402349558587191108735312417574844528004093660668841381304135881862532314825897181275022652130888078324857745457852497772167269316627341381870226027949029309097496269402497985821747354911359481981380108940141059427026681592673448066 (-561084512952113270067/114062500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_47 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 2383307531827493769160032794571330635558843894123307767798739533366154251295210736011158472132476131348461540626591972370152971553050000701380918285283088142079927295429701818458603000904360574571627237330575120501205404336554547445196950881370378 (-89152576208548155147/17885000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_48 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 2727815576653850204814365510457811358867399206677511298662193555805859087142180704766236547466315843613790923118154287639748372433165811587205685658177633168983818404991698690389725918857956213564194489225493246247738495203993717865432683995361410 (-54268917769981247588139/11178125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_49 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 2414424837008852051235206759934173238716504672008771216016485404111155357095639554587569265762646719374315786095365633498038007224656727594178840156300994098481714268551738796306425750410905073923936801951679361096049795661197004432636502382809218 (-3399881091424690881681/698632812500000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_50 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 3190897952789932026571537378835055642033024948377070639135561433080720176676169377276866056774104691126293291517310419217096253227526805178563454972314670077915316220501152714793095947030584214377706265732605314881761418287757425742833348564451458 (-112619904986408698701903/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_51 : ReplayLeaf 332 14 := (decodeReplayLeaf 14 370072062671649261723699739656265576675255611460235866168277780065251021070702602999882866430308706156179102261581449880347957459778635098627622977077565439659488535067963430770715254807550893067315604822356747907202 (-2032404018728690126367709/447125000000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_52 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 2747579102588141393307260107341204665064732461824054737843964872601370295856662905644711298863667034956743726461642178362413888572291519405300237584509282501606219966781749626363712534518928826495670455881196524206459453263577109135793341149675786 (-108545409244587165940653/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_53 : ReplayLeaf 332 14 := (decodeReplayLeaf 16 2726061393966306498551245947050890328318149420650022695480487566893766576929042258055338017260559189387219958997757065341798659930228683099091074566426752093498577734176200135210147701242873053502998509264613368915342947310649928674799289430114570 (-108548472328266039187233/22356250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band3Tail0090_54 : ReplayLeaf 332 14 := (decodeReplayLeaf 14 370072067808500728079532102211140353626576601118838154789952278924414153333778702632496381956917731490821489062903255492638161569303686532967334903947856636956703360776894497035376243263122547553781801803119138754688 (-2032404046016620582692709/447125000000000000000000:ℚ) true)

private def tree_relativeHlawka350Band3Tail0090 : ChartTree 332 14 :=
  .split 0 true
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.split 0 false
              (.split 0 true
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.split 0 false
                        (.split 2 false
                          (.leaf leaf_relativeHlawka350Band3Tail0090_0)
                          (.leaf leaf_relativeHlawka350Band3Tail0090_1))
                        (.split 2 false
                          (.leaf leaf_relativeHlawka350Band3Tail0090_2)
                          (.leaf leaf_relativeHlawka350Band3Tail0090_3)))
                      (.split 0 false
                        (.split 2 false
                          (.leaf leaf_relativeHlawka350Band3Tail0090_4)
                          (.leaf leaf_relativeHlawka350Band3Tail0090_5))
                        (.split 2 false
                          (.leaf leaf_relativeHlawka350Band3Tail0090_6)
                          (.leaf leaf_relativeHlawka350Band3Tail0090_7))))
                    (.split 1 false
                      (.leaf leaf_relativeHlawka350Band3Tail0090_8)
                      (.leaf leaf_relativeHlawka350Band3Tail0090_9)))
                  (.split 2 true
                    (.split 2 false
                      (.split 0 false
                        (.leaf leaf_relativeHlawka350Band3Tail0090_10)
                        (.leaf leaf_relativeHlawka350Band3Tail0090_11))
                      (.leaf leaf_relativeHlawka350Band3Tail0090_12))
                    (.leaf leaf_relativeHlawka350Band3Tail0090_13)))
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.split 2 true
                        (.leaf leaf_relativeHlawka350Band3Tail0090_14)
                        (.leaf leaf_relativeHlawka350Band3Tail0090_15))
                      (.leaf leaf_relativeHlawka350Band3Tail0090_16))
                    (.split 1 false
                      (.leaf leaf_relativeHlawka350Band3Tail0090_17)
                      (.leaf leaf_relativeHlawka350Band3Tail0090_18)))
                  (.split 2 false
                    (.leaf leaf_relativeHlawka350Band3Tail0090_19)
                    (.leaf leaf_relativeHlawka350Band3Tail0090_20))))
              (.leaf leaf_relativeHlawka350Band3Tail0090_21))
            (.split 0 false
              (.leaf leaf_relativeHlawka350Band3Tail0090_22)
              (.leaf leaf_relativeHlawka350Band3Tail0090_23)))
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka350Band3Tail0090_24)
              (.leaf leaf_relativeHlawka350Band3Tail0090_25))
            (.split 2 false
              (.leaf leaf_relativeHlawka350Band3Tail0090_26)
              (.leaf leaf_relativeHlawka350Band3Tail0090_27))))
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka350Band3Tail0090_28)
              (.leaf leaf_relativeHlawka350Band3Tail0090_29))
            (.leaf leaf_relativeHlawka350Band3Tail0090_30))
          (.split 0 false
            (.leaf leaf_relativeHlawka350Band3Tail0090_31)
            (.leaf leaf_relativeHlawka350Band3Tail0090_32))))
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka350Band3Tail0090_33)
            (.leaf leaf_relativeHlawka350Band3Tail0090_34))
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka350Band3Tail0090_35)
              (.leaf leaf_relativeHlawka350Band3Tail0090_36))
            (.leaf leaf_relativeHlawka350Band3Tail0090_37)))
        (.split 1 false
          (.leaf leaf_relativeHlawka350Band3Tail0090_38)
          (.split 2 false
            (.leaf leaf_relativeHlawka350Band3Tail0090_39)
            (.leaf leaf_relativeHlawka350Band3Tail0090_40)))))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 false
            (.leaf leaf_relativeHlawka350Band3Tail0090_41)
            (.split 1 true
              (.leaf leaf_relativeHlawka350Band3Tail0090_42)
              (.leaf leaf_relativeHlawka350Band3Tail0090_43)))
          (.split 1 true
            (.leaf leaf_relativeHlawka350Band3Tail0090_44)
            (.leaf leaf_relativeHlawka350Band3Tail0090_45)))
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka350Band3Tail0090_46)
            (.leaf leaf_relativeHlawka350Band3Tail0090_47))
          (.split 0 false
            (.leaf leaf_relativeHlawka350Band3Tail0090_48)
            (.leaf leaf_relativeHlawka350Band3Tail0090_49))))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_relativeHlawka350Band3Tail0090_50)
          (.leaf leaf_relativeHlawka350Band3Tail0090_51))
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka350Band3Tail0090_52)
            (.leaf leaf_relativeHlawka350Band3Tail0090_53))
          (.leaf leaf_relativeHlawka350Band3Tail0090_54))))

private def supportIndex_relativeHlawka350Band3Tail0090 {n : ℕ} (start : ℕ) (h : start+n≤332)
    (j : Fin n) : Fin 332 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka350Band3Tail0090_through64 : ∀ j : Fin 64, ((model_relativeHlawka350Band3Tail0090.support (supportIndex_relativeHlawka350Band3Tail0090 0 (by decide) j)).witness).Valid supportGridRelative37d10n128 (37/27:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band3Tail0090_through128 : ∀ j : Fin 64, ((model_relativeHlawka350Band3Tail0090.support (supportIndex_relativeHlawka350Band3Tail0090 64 (by decide) j)).witness).Valid supportGridRelative37d10n128 (37/27:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band3Tail0090_through192 : ∀ j : Fin 64, ((model_relativeHlawka350Band3Tail0090.support (supportIndex_relativeHlawka350Band3Tail0090 128 (by decide) j)).witness).Valid supportGridRelative37d10n128 (37/27:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band3Tail0090_through256 : ∀ j : Fin 64, ((model_relativeHlawka350Band3Tail0090.support (supportIndex_relativeHlawka350Band3Tail0090 192 (by decide) j)).witness).Valid supportGridRelative37d10n128 (37/27:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band3Tail0090_through320 : ∀ j : Fin 64, ((model_relativeHlawka350Band3Tail0090.support (supportIndex_relativeHlawka350Band3Tail0090 256 (by decide) j)).witness).Valid supportGridRelative37d10n128 (37/27:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band3Tail0090_through332 : ∀ j : Fin 12, ((model_relativeHlawka350Band3Tail0090.support (supportIndex_relativeHlawka350Band3Tail0090 320 (by decide) j)).witness).Valid supportGridRelative37d10n128 (37/27:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band3Tail0090 : ∀ j, ((model_relativeHlawka350Band3Tail0090.support j).witness).Valid supportGridRelative37d10n128 (37/27:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band3Tail0090 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka350Band3Tail0090_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band3Tail0090 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka350Band3Tail0090_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band3Tail0090 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka350Band3Tail0090_through192 a
    rwa [hEq] at hValid
  by_cases ht256 : j.val<256
  · let a : Fin 64 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band3Tail0090 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_relativeHlawka350Band3Tail0090_through256 a
    rwa [hEq] at hValid
  by_cases ht320 : j.val<320
  · let a : Fin 64 := ⟨j.val-256,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band3Tail0090 256 (by decide) a=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have hValid := support_relativeHlawka350Band3Tail0090_through320 a
    rwa [hEq] at hValid
  by_cases ht332 : j.val<332
  · let a : Fin 12 := ⟨j.val-320,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band3Tail0090 320 (by decide) a=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have hValid := support_relativeHlawka350Band3Tail0090_through332 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka350Band3Tail0090_0_valid : leaf_relativeHlawka350Band3Tail0090_0.Valid model_relativeHlawka350Band3Tail0090 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_0 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_1_valid : leaf_relativeHlawka350Band3Tail0090_1.Valid model_relativeHlawka350Band3Tail0090 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_1 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_2_valid : leaf_relativeHlawka350Band3Tail0090_2.Valid model_relativeHlawka350Band3Tail0090 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_2 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_3_valid : leaf_relativeHlawka350Band3Tail0090_3.Valid model_relativeHlawka350Band3Tail0090 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_3 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_4_valid : leaf_relativeHlawka350Band3Tail0090_4.Valid model_relativeHlawka350Band3Tail0090 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_4 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_5_valid : leaf_relativeHlawka350Band3Tail0090_5.Valid model_relativeHlawka350Band3Tail0090 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_5 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_6_valid : leaf_relativeHlawka350Band3Tail0090_6.Valid model_relativeHlawka350Band3Tail0090 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_6 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_7_valid : leaf_relativeHlawka350Band3Tail0090_7.Valid model_relativeHlawka350Band3Tail0090 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_7 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_8_valid : leaf_relativeHlawka350Band3Tail0090_8.Valid model_relativeHlawka350Band3Tail0090 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka350Band3Tail0090_8 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_9_valid : leaf_relativeHlawka350Band3Tail0090_9.Valid model_relativeHlawka350Band3Tail0090 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka350Band3Tail0090_9 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_10_valid : leaf_relativeHlawka350Band3Tail0090_10.Valid model_relativeHlawka350Band3Tail0090 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka350Band3Tail0090_10 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_11_valid : leaf_relativeHlawka350Band3Tail0090_11.Valid model_relativeHlawka350Band3Tail0090 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka350Band3Tail0090_11 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_12_valid : leaf_relativeHlawka350Band3Tail0090_12.Valid model_relativeHlawka350Band3Tail0090 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_12 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_13_valid : leaf_relativeHlawka350Band3Tail0090_13.Valid model_relativeHlawka350Band3Tail0090 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka350Band3Tail0090_13 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_14_valid : leaf_relativeHlawka350Band3Tail0090_14.Valid model_relativeHlawka350Band3Tail0090 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka350Band3Tail0090_14 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_15_valid : leaf_relativeHlawka350Band3Tail0090_15.Valid model_relativeHlawka350Band3Tail0090 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka350Band3Tail0090_15 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_16_valid : leaf_relativeHlawka350Band3Tail0090_16.Valid model_relativeHlawka350Band3Tail0090 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka350Band3Tail0090_16 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_17_valid : leaf_relativeHlawka350Band3Tail0090_17.Valid model_relativeHlawka350Band3Tail0090 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka350Band3Tail0090_17 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_18_valid : leaf_relativeHlawka350Band3Tail0090_18.Valid model_relativeHlawka350Band3Tail0090 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka350Band3Tail0090_18 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_19_valid : leaf_relativeHlawka350Band3Tail0090_19.Valid model_relativeHlawka350Band3Tail0090 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_19 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_20_valid : leaf_relativeHlawka350Band3Tail0090_20.Valid model_relativeHlawka350Band3Tail0090 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_20 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_21_valid : leaf_relativeHlawka350Band3Tail0090_21.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka350Band3Tail0090_21 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_22_valid : leaf_relativeHlawka350Band3Tail0090_22.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka350Band3Tail0090_22 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_23_valid : leaf_relativeHlawka350Band3Tail0090_23.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka350Band3Tail0090_23 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_24_valid : leaf_relativeHlawka350Band3Tail0090_24.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_24 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_25_valid : leaf_relativeHlawka350Band3Tail0090_25.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_25 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_26_valid : leaf_relativeHlawka350Band3Tail0090_26.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_26 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_27_valid : leaf_relativeHlawka350Band3Tail0090_27.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_27 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_28_valid : leaf_relativeHlawka350Band3Tail0090_28.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_28 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_29_valid : leaf_relativeHlawka350Band3Tail0090_29.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_29 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_30_valid : leaf_relativeHlawka350Band3Tail0090_30.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka350Band3Tail0090_30 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_31_valid : leaf_relativeHlawka350Band3Tail0090_31.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka350Band3Tail0090_31 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_32_valid : leaf_relativeHlawka350Band3Tail0090_32.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka350Band3Tail0090_32 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_33_valid : leaf_relativeHlawka350Band3Tail0090_33.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka350Band3Tail0090_33 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_34_valid : leaf_relativeHlawka350Band3Tail0090_34.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka350Band3Tail0090_34 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_35_valid : leaf_relativeHlawka350Band3Tail0090_35.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_35 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_36_valid : leaf_relativeHlawka350Band3Tail0090_36.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_36 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_37_valid : leaf_relativeHlawka350Band3Tail0090_37.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka350Band3Tail0090_37 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_38_valid : leaf_relativeHlawka350Band3Tail0090_38.Valid model_relativeHlawka350Band3Tail0090 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka350Band3Tail0090_38 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_39_valid : leaf_relativeHlawka350Band3Tail0090_39.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_39 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_40_valid : leaf_relativeHlawka350Band3Tail0090_40.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_40 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_41_valid : leaf_relativeHlawka350Band3Tail0090_41.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka350Band3Tail0090_41 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_42_valid : leaf_relativeHlawka350Band3Tail0090_42.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka350Band3Tail0090_42 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_43_valid : leaf_relativeHlawka350Band3Tail0090_43.Valid model_relativeHlawka350Band3Tail0090 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka350Band3Tail0090_43 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_44_valid : leaf_relativeHlawka350Band3Tail0090_44.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka350Band3Tail0090_44 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_45_valid : leaf_relativeHlawka350Band3Tail0090_45.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka350Band3Tail0090_45 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_46_valid : leaf_relativeHlawka350Band3Tail0090_46.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka350Band3Tail0090_46 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_47_valid : leaf_relativeHlawka350Band3Tail0090_47.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka350Band3Tail0090_47 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_48_valid : leaf_relativeHlawka350Band3Tail0090_48.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka350Band3Tail0090_48 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_49_valid : leaf_relativeHlawka350Band3Tail0090_49.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka350Band3Tail0090_49 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_50_valid : leaf_relativeHlawka350Band3Tail0090_50.Valid model_relativeHlawka350Band3Tail0090 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka350Band3Tail0090_50 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_51_valid : leaf_relativeHlawka350Band3Tail0090_51.Valid model_relativeHlawka350Band3Tail0090 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka350Band3Tail0090_51 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_52_valid : leaf_relativeHlawka350Band3Tail0090_52.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka350Band3Tail0090_52 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_53_valid : leaf_relativeHlawka350Band3Tail0090_53.Valid model_relativeHlawka350Band3Tail0090 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka350Band3Tail0090_53 (by decide +kernel)
private theorem leaf_relativeHlawka350Band3Tail0090_54_valid : leaf_relativeHlawka350Band3Tail0090_54.Valid model_relativeHlawka350Band3Tail0090 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band3Tail0090) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka350Band3Tail0090_54 (by decide +kernel)

private theorem valid_relativeHlawka350Band3Tail0090 : tree_relativeHlawka350Band3Tail0090.Valid model_relativeHlawka350Band3Tail0090 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka350Band3Tail0090_0_valid,leaf_relativeHlawka350Band3Tail0090_1_valid⟩,⟨leaf_relativeHlawka350Band3Tail0090_2_valid,leaf_relativeHlawka350Band3Tail0090_3_valid⟩⟩,⟨⟨leaf_relativeHlawka350Band3Tail0090_4_valid,leaf_relativeHlawka350Band3Tail0090_5_valid⟩,⟨leaf_relativeHlawka350Band3Tail0090_6_valid,leaf_relativeHlawka350Band3Tail0090_7_valid⟩⟩⟩,⟨leaf_relativeHlawka350Band3Tail0090_8_valid,leaf_relativeHlawka350Band3Tail0090_9_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka350Band3Tail0090_10_valid,leaf_relativeHlawka350Band3Tail0090_11_valid⟩,leaf_relativeHlawka350Band3Tail0090_12_valid⟩,leaf_relativeHlawka350Band3Tail0090_13_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka350Band3Tail0090_14_valid,leaf_relativeHlawka350Band3Tail0090_15_valid⟩,leaf_relativeHlawka350Band3Tail0090_16_valid⟩,⟨leaf_relativeHlawka350Band3Tail0090_17_valid,leaf_relativeHlawka350Band3Tail0090_18_valid⟩⟩,⟨leaf_relativeHlawka350Band3Tail0090_19_valid,leaf_relativeHlawka350Band3Tail0090_20_valid⟩⟩⟩,leaf_relativeHlawka350Band3Tail0090_21_valid⟩,⟨leaf_relativeHlawka350Band3Tail0090_22_valid,leaf_relativeHlawka350Band3Tail0090_23_valid⟩⟩,⟨⟨leaf_relativeHlawka350Band3Tail0090_24_valid,leaf_relativeHlawka350Band3Tail0090_25_valid⟩,⟨leaf_relativeHlawka350Band3Tail0090_26_valid,leaf_relativeHlawka350Band3Tail0090_27_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka350Band3Tail0090_28_valid,leaf_relativeHlawka350Band3Tail0090_29_valid⟩,leaf_relativeHlawka350Band3Tail0090_30_valid⟩,⟨leaf_relativeHlawka350Band3Tail0090_31_valid,leaf_relativeHlawka350Band3Tail0090_32_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka350Band3Tail0090_33_valid,leaf_relativeHlawka350Band3Tail0090_34_valid⟩,⟨⟨leaf_relativeHlawka350Band3Tail0090_35_valid,leaf_relativeHlawka350Band3Tail0090_36_valid⟩,leaf_relativeHlawka350Band3Tail0090_37_valid⟩⟩,⟨leaf_relativeHlawka350Band3Tail0090_38_valid,⟨leaf_relativeHlawka350Band3Tail0090_39_valid,leaf_relativeHlawka350Band3Tail0090_40_valid⟩⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka350Band3Tail0090_41_valid,⟨leaf_relativeHlawka350Band3Tail0090_42_valid,leaf_relativeHlawka350Band3Tail0090_43_valid⟩⟩,⟨leaf_relativeHlawka350Band3Tail0090_44_valid,leaf_relativeHlawka350Band3Tail0090_45_valid⟩⟩,⟨⟨leaf_relativeHlawka350Band3Tail0090_46_valid,leaf_relativeHlawka350Band3Tail0090_47_valid⟩,⟨leaf_relativeHlawka350Band3Tail0090_48_valid,leaf_relativeHlawka350Band3Tail0090_49_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka350Band3Tail0090_50_valid,leaf_relativeHlawka350Band3Tail0090_51_valid⟩,⟨⟨leaf_relativeHlawka350Band3Tail0090_52_valid,leaf_relativeHlawka350Band3Tail0090_53_valid⟩,leaf_relativeHlawka350Band3Tail0090_54_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka350Band3Tail0090 (p : ℝ) (hpa : (147/40 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1437534199/1073100000 : ℝ) (7128455571/3577000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (1/4 : ℝ)*pair X 0 0 - pair X 0 1 ≤ 0)  : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka350Band3Tail0090.orders model_relativeHlawka350Band3Tail0090.signs := by
    simpa only [model_relativeHlawka350Band3Tail0090,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka350Band3Tail0090.orders model_relativeHlawka350Band3Tail0090.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka350Band3Tail0090.orders model_relativeHlawka350Band3Tail0090.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka350Band3Tail0090.caps j).Valid (147/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka350Band3Tail0090_0_valid
    · exact cap_relativeHlawka350Band3Tail0090_1_valid
    · exact cap_relativeHlawka350Band3Tail0090_2_valid
    · exact cap_relativeHlawka350Band3Tail0090_3_valid
    · exact cap_relativeHlawka350Band3Tail0090_4_valid
    · exact cap_relativeHlawka350Band3Tail0090_5_valid
    · exact cap_relativeHlawka350Band3Tail0090_6_valid
    · exact cap_relativeHlawka350Band3Tail0090_7_valid
    · exact cap_relativeHlawka350Band3Tail0090_8_valid
    · exact cap_relativeHlawka350Band3Tail0090_9_valid
    · exact cap_relativeHlawka350Band3Tail0090_10_valid
    · exact cap_relativeHlawka350Band3Tail0090_11_valid
    · exact cap_relativeHlawka350Band3Tail0090_12_valid
    · exact cap_relativeHlawka350Band3Tail0090_13_valid
  have hExtra : model_relativeHlawka350Band3Tail0090.extra.eval (chartPoint p X)≤model_relativeHlawka350Band3Tail0090.extra.bound := by
    simp only [model_relativeHlawka350Band3Tail0090,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka350Band3Tail0090.signs i (model_relativeHlawka350Band3Tail0090.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka350Band3Tail0090 p (147/40 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridRelative37d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative37d10n128,support_relativeHlawka350Band3Tail0090,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_relativeHlawka350Band3Tail0090 valid_relativeHlawka350Band3Tail0090
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (147/40 : ℝ)≤p) (hb : p≤(37/10 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 1 → Prop := ![((1/4 : ℝ)*pair X 0 0-pair X 0 1≤0)]
    OrderedChart p (1437534199/1073100000 : ℝ) (7128455571/3577000000 : ℝ) (148017/200000 : ℝ) X (O i) (fun _ _ => true) → E i → False := by
  intro O E h he
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka350Band3Tail0090 p ha hb X h he

#print axioms solution
