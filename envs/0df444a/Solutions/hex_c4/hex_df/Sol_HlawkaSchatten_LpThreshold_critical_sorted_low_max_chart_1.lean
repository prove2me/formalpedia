-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_low_max_chart_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T16:38:44.055111+00:00
-- url     : https://prove2.me/submissions/0cf6d83a-46df-4e2b-8313-7985138e29fc

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 45000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false


section
namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q

theorem moment_convex {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  simp only [smul_eq_mul,moment]
  have h : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*a) (t*b)
  have hj := (convexOn_rpow hq).2
    (show |a| ∈ Ici 0 from abs_nonneg a) (show |b| ∈ Ici 0 from abs_nonneg b) hs ht hst
  exact (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)).trans hj

theorem moment_even (q x : ℝ) : moment q (-x) = moment q x := by
  simp [moment]

private theorem paired_mean_of_order {q a b m : ℝ} (hq : 1 ≤ q) (ham : a ≤ m) (hmb : m ≤ b) :
    moment q m + moment q (a+b-m) ≤ moment q a+moment q b := by
  by_cases he : a=b
  · subst b
    have hm : m=a := le_antisymm hmb ham
    rw [hm,show a+a-a=a by ring]
  have hab : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ham.trans hmb) he)
  let t := (m-a)/(b-a)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ham) hab.le
  have h1 : t ≤ 1 := (div_le_iff₀ hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (sub_nonneg.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    h0 (sub_nonneg.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul, ha] at hC
  simp only [smul_eq_mul, hb] at hD
  linarith only [hC,hD]

private theorem paired_mean {q a b m : ℝ} (hq : 1 ≤ q) (hmin : min a b ≤ m) (hmax : m ≤ max a b) :
    moment q m+moment q (a+b-m) ≤ moment q a+moment q b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    exact paired_mean_of_order hq hmin hmax
  · rw [min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax
    have hh := paired_mean_of_order hq hmin hmax
    rw [add_comm b a,add_comm (moment q b) (moment q a)] at hh
    exact hh

theorem median_exists (a b c : ℝ) :
    ∃ m : ℝ, (min a b ≤ m ∧ m ≤ max a b) ∧
      (min a c ≤ m ∧ m ≤ max a c) ∧ (min b c ≤ m ∧ m ≤ max b c) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨b,⟨(min_le_right ..),le_max_right ..⟩,
        ⟨(min_le_left ..).trans hab,hbc.trans (le_max_right ..)⟩,
        ⟨min_le_left ..,le_max_left ..⟩⟩
    · rcases le_total a c with hac | hca
      · exact ⟨c,⟨(min_le_left ..).trans hac,hcb.trans (le_max_right ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
          ⟨(min_le_right ..).trans hca,hab.trans (le_max_left ..)⟩⟩
  · rcases le_total a c with hac | hca
    · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
        ⟨(min_le_left ..).trans hba,hac.trans (le_max_right ..)⟩⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨c,⟨(min_le_right ..).trans hbc,hca.trans (le_max_left ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨b,⟨min_le_right ..,le_max_right ..⟩,
          ⟨(min_le_right ..).trans hcb,hba.trans (le_max_left ..)⟩,
          ⟨min_le_left ..,le_max_left ..⟩⟩

theorem half_weight_scalar_budget {q a b c w1 w2 w3 : ℝ} (hq : 1 ≤ q)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w1+w2+w3=1/2) :
    ∃ h : ℝ, (1/2)*moment q ((a+b+c-h)/2) + w1*moment q ((a-b-c-h)/2)
      + w2*moment q ((-a+b-c-h)/2) + w3*moment q ((-a-b+c-h)/2) ≤
      (w2+w3)*moment q a+(w1+w3)*moment q b+(w1+w2)*moment q c := by
  obtain ⟨m,hab,hac,hbc⟩ := median_exists a b c
  refine ⟨a+b+c-2*m, ?_⟩
  rw [show (a+b+c-(a+b+c-2*m))/2=m by ring,
      show (a-b-c-(a+b+c-2*m))/2= -(b+c-m) by ring,
      show (-a+b-c-(a+b+c-2*m))/2= -(a+c-m) by ring,
      show (-a-b+c-(a+b+c-2*m))/2= -(a+b-m) by ring]
  simp only [moment_even]
  have h1 := mul_le_mul_of_nonneg_left (paired_mean hq hbc.1 hbc.2) hw1
  have h2 := mul_le_mul_of_nonneg_left (paired_mean hq hac.1 hac.2) hw2
  have h3 := mul_le_mul_of_nonneg_left (paired_mean hq hab.1 hab.2) hw3
  rw [← hsum]
  linarith only [h1,h2,h3]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 3000000

def signCenters {E : Type*} [AddCommGroup E] (a b c : E) : Fin 4 → E :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

def ScalarBudget (q : ℝ) (w : Fin 4 → ℝ) (k : ℝ) : Prop :=
  ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ k ∧
    ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
      (∑ i, w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)) ≤
        ∑ j, α j*moment q (x j)


noncomputable def criticalQ : ℝ := Real.log 3/Real.log 2

end HlawkaSchatten.Threshold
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

/-- A signed linear combination of scalar power moments of affine forms. -/
noncomputable def affinePowerSum {ι : Type*} [Fintype ι] (q : ℝ) (w c u v : ι → ℝ)
    (x y : ℝ) : ℝ := ∑ i,w i*moment q (c i+u i*x+v i*y)

/-- A partial derivative divided by the common power q. -/
noncomputable def affinePowerPartial {ι : Type*} [Fintype ι] (q : ℝ) (w c u v d : ι → ℝ)
    (x y : ℝ) : ℝ := ∑ i,w i*d i*signedMoment q (c i+u i*x+v i*y)

private theorem affinePower_line_deriv {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) (x y r : ℝ) :
    HasDerivAt (fun t => affinePowerSum q w c u v (t*x) (t*y))
      (q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
           y*affinePowerPartial q w c u v v (r*x) (r*y))) r := by
  have H (i : ι) :
      HasDerivAt (fun t => w i*moment q (c i+u i*(t*x)+v i*(t*y)))
        (w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y))) r := by
    have h₁ := ((hasDerivAt_id r).mul_const x).const_mul (u i) |>.const_add (c i)
    have h₂ := ((hasDerivAt_id r).mul_const y).const_mul (v i)
    simpa only [Function.comp_apply,Pi.add_apply,id_eq,one_mul] using
      ((hasDerivAt_moment hq _).comp r (h₁.add h₂)).const_mul (w i)
  have Hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)
  have hder : (∑ i,w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y)))=
      q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
          y*affinePowerPartial q w c u v v (r*x) (r*y)) := by
    unfold affinePowerPartial
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hder] at Hsum
  exact Hsum

theorem affinePowerSum_le_midpoint {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) {rx ry lx ly x y : ℝ}
    (hlx : 0≤lx) (hly : 0≤ly) (hx : |x|≤rx) (hy : |y|≤ry)
    (gx : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v u a b|≤lx)
    (gy : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v v a b|≤ly) :
    affinePowerSum q w c u v x y≤affinePowerSum q w c u v 0 0+q*(rx*lx+ry*ly) := by
  let F (t : ℝ) := affinePowerSum q w c u v (t*x) (t*y)
  obtain ⟨t,ht,hder⟩ := exists_deriv_eq_slope F (show (0:ℝ)<1 by norm_num)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).continuousAt.continuousWithinAt)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).differentiableAt.differentiableWithinAt)
  rw [(affinePower_line_deriv hq w c u v x y t).deriv] at hder
  have hscale (z R : ℝ) (h : |z|≤R) : |t*z|≤R := by
    rw [abs_mul,abs_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg z)).trans_eq (one_mul _)|>.trans h
  have Hx := gx _ _ (hscale _ _ hx) (hscale _ _ hy)
  have Hy := gy _ _ (hscale _ _ hx) (hscale _ _ hy)
  have hprod (z a L R : ℝ) (hz : |z|≤R) (ha : |a|≤L) (hL : 0≤L) : z*a≤R*L := by
    calc
      z*a ≤ |z*a| := le_abs_self _
      _ = |z| * |a| := abs_mul _ _
      _ ≤ |z| * L := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ ≤ R*L := mul_le_mul_of_nonneg_right hz hL
  have H := mul_le_mul_of_nonneg_left (add_le_add (hprod _ _ _ _ hx Hx hlx)
    (hprod _ _ _ _ hy Hy hly)) (zero_lt_one.trans hq).le
  simp only [F,one_mul,zero_mul,sub_zero,div_one] at hder
  linarith only [hder,H]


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

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩

def RatInterval.sum {ι : Type*} [Fintype ι] (F : ι → RatInterval) : RatInterval :=
  ⟨∑ i,(F i).lo,∑ i,(F i).hi⟩

def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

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

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩

def affineArgumentInterval (c u v rx ry : ℚ) : RatInterval :=
  ⟨c - |u| * rx - |v| * ry,c + |u| * rx + |v| * ry⟩

theorem affineArgument_contains {c u v rx ry : ℚ} {a b : ℝ}
    (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
    (affineArgumentInterval c u v rx ry).Contains ((c:ℝ)+(u:ℝ)*a+(v:ℝ)*b) := by
  have A : |(u:ℝ)*a|≤|(u:ℝ)| * (rx:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have B : |(v:ℝ)*b|≤|(v:ℝ)| * (ry:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  obtain ⟨al,au⟩ := abs_le.mp A
  obtain ⟨bl,bu⟩ := abs_le.mp B
  simp only [affineArgumentInterval,RatInterval.Contains,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_abs]
  constructor <;> linarith only [al,au,bl,bu]

def affinePowerBound {ι : Type*} [Fintype ι] (w u v : ι → ℚ) (center slope : ι → RatInterval)
    (rx ry qUpper : ℚ) : ℚ :=
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  C.hi+qUpper*(rx*U.absUpper+ry*V.absUpper)

theorem affinePowerBound_sound {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℚ) (center slope : ι → RatInterval) {rx ry qUpper : ℚ}
    (hqUpper : q≤(qUpper:ℝ)) (hc : ∀ i,(center i).Contains (moment q (c i:ℝ)))
    (hj : ∀ i t, (affineArgumentInterval (c i) (u i) (v i) rx ry).Contains t →
      (slope i).Contains (signedMoment q t)) {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤
      (affinePowerBound w u v center slope rx ry qUpper:ℝ) := by
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  let pp (d : ι → ℚ) (a b : ℝ) :=
    affinePowerPartial q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i)
      (fun i => d i) a b
  have H (d : ι → ℚ) (a b : ℝ) (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
      |pp d a b|≤((RatInterval.sum fun i => (slope i).scale (w i*d i)).absUpper:ℝ) := by
    have h := RatInterval.contains_sum fun i =>
      RatInterval.contains_scale (hj i _ (affineArgument_contains ha hb)) (w i*d i)
    simpa only [pp,affinePowerPartial,Rat.cast_mul] using RatInterval.abs_le_upper h
  have hmid := RatInterval.contains_sum fun i => RatInterval.contains_scale (hc i) (w i)
  have hm : affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) 0 0≤(C.hi:ℝ) := by
    simpa only [affinePowerSum,mul_zero,add_zero] using hmid.2
  have hx₀ := (abs_nonneg _).trans hx
  have hy₀ := (abs_nonneg _).trans hy
  have hxZero : |(0:ℝ)|≤(rx:ℝ) := by simpa only [abs_zero] using hx₀
  have hyZero : |(0:ℝ)|≤(ry:ℝ) := by simpa only [abs_zero] using hy₀
  have hU : (0:ℝ)≤U.absUpper := (abs_nonneg _).trans (H u 0 0 hxZero hyZero)
  have hV : (0:ℝ)≤V.absUpper := (abs_nonneg _).trans (H v 0 0 hxZero hyZero)
  apply (affinePowerSum_le_midpoint hq _ _ _ _ hU hV hx hy (H u) (H v)).trans
  unfold affinePowerBound
  push_cast
  exact add_le_add hm (mul_le_mul_of_nonneg_right hqUpper
    (add_nonneg (mul_nonneg hx₀ hU) (mul_nonneg hy₀ hV)))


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

def signedPowerInterval (t : ℚ) (b : RatInterval) : RatInterval :=
  if 0≤t then b else ⟨-b.hi,-b.lo⟩

theorem signedPowerInterval_sound {t lo hi : ℚ} {b : PowerIntervalCertificate}
    (hb : b.Valid |t| lo hi) (hlo : 0<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ)) :
    (signedPowerInterval t b.values).Contains (signedMoment q (t:ℝ)) := by
  have H := PowerIntervalCertificate.sound hb hlo hl hh
  rw [signedPowerInterval,signedMoment]
  by_cases ht : 0≤t
  · have ht' : (0:ℝ)≤t := by exact_mod_cast ht
    rw [if_pos ht,if_pos ht']
    simpa only [abs_of_nonneg ht] using H
  · have ht' : ¬ (0:ℝ)≤t := by exact_mod_cast ht
    have H' : b.values.Contains ((-(t:ℝ))^(q-1)) := by
      simpa only [abs_of_neg (lt_of_not_ge ht),Rat.cast_neg] using H
    rw [if_neg ht,if_neg ht']
    simp only [RatInterval.Contains,Rat.cast_neg]
    exact ⟨neg_le_neg H'.2,neg_le_neg H'.1⟩

structure PowerRowCertificate where
  center : PowerIntervalCertificate
  left : PowerIntervalCertificate
  right : PowerIntervalCertificate

def PowerRowCertificate.slopes (b : PowerRowCertificate) (arg : RatInterval) : RatInterval :=
  ⟨(signedPowerInterval arg.lo b.left.values).lo,(signedPowerInterval arg.hi b.right.values).hi⟩

def PowerRowCertificate.Valid (b : PowerRowCertificate) (c : ℚ) (arg : RatInterval)
    (lo hi : ℚ) : Prop :=
  b.center.Valid |c| lo hi ∧ b.left.Valid |arg.lo| (lo-1) (hi-1) ∧
    b.right.Valid |arg.hi| (lo-1) (hi-1)

instance (b : PowerRowCertificate) (c : ℚ) (arg : RatInterval) (lo hi : ℚ) :
    Decidable (b.Valid c arg lo hi) := by
  unfold PowerRowCertificate.Valid
  infer_instance

private theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
    {lo hi : ℚ} (hb : b.Valid c arg lo hi) (hlo : 1<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
      b.center.values.Contains (moment q (c:ℝ)) ∧
      ∀ t, arg.Contains t → (b.slopes arg).Contains (signedMoment q t) := by
  have H : b.center.values.Contains (|(c:ℝ)|^q) := by
    simpa only [Rat.cast_abs] using PowerIntervalCertificate.sound hb.1 (zero_lt_one.trans hlo) hl hh
  refine ⟨H,?_⟩
  intro t ht
  have hsub : 0<lo-1 := sub_pos.mpr hlo
  have hl' : ((lo-1:ℚ):ℝ)≤q-1 := by simpa using sub_le_sub_right hl 1
  have hh' : q-1≤((hi-1:ℚ):ℝ) := by simpa using sub_le_sub_right hh 1
  have hq : 1≤q := (show (1:ℝ)<lo by exact_mod_cast hlo).le.trans hl
  exact ⟨(signedPowerInterval_sound hb.2.1 hsub hl' hh').1.trans (signedMoment_mono hq ht.1),
    (signedMoment_mono hq ht.2).trans (signedPowerInterval_sound hb.2.2 hsub hl' hh').2⟩

theorem affinePowerSum_nonpos_of_certificate {ι : Type*} [Fintype ι] {q : ℝ}
    (w c u v : ι → ℚ) (certificate : ι → PowerRowCertificate) {rx ry lo hi : ℚ}
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (valid : ∀ i,(certificate i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)
    (total : affinePowerBound w u v (fun i => (certificate i).center.values)
      (fun i => (certificate i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)
    {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤0 := by
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have h (i : ι) := PowerRowCertificate.sound (valid i) hlo hl hh
  exact (affinePowerBound_sound hq w c u v _ _ hh (fun i => (h i).1)
    (fun i => (h i).2) hx hy).trans (by exact_mod_cast total)


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.mulNonneg (a b : RatInterval) : RatInterval := ⟨a.lo*b.lo,a.hi*b.hi⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

def RatInterval.maximum (a b : RatInterval) : RatInterval :=
  ⟨max a.lo b.lo,max a.hi b.hi⟩

theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))

theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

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

def RatInterval.divPos (a b : RatInterval) : RatInterval :=
  a.mul b.reciprocal

theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private def logTwo : LogWitness := ⟨1,1,1⟩
private def logThree : LogWitness := ⟨3,2,1⟩

private theorem criticalQ_bounds_of_integer_logs {lo hi : ℚ}
    (hlo₀ : (0:ℚ)≤lo) (hhi₀ : (0:ℚ)≤hi)
    (hlo : lo*(logTwo.bounds.2:ℚ)≤(logThree.bounds.1:ℚ))
    (hhi : (logThree.bounds.2:ℚ)≤hi*(logTwo.bounds.1:ℚ)) :
    (lo:ℝ)≤criticalQ ∧ criticalQ≤(hi:ℝ) := by
  have h₂ := LogWitness.sound (a:=logTwo) (x:=2) (by decide +kernel)
  have h₃ := LogWitness.sound (a:=logThree) (x:=3) (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at h₂ h₃
  have hS : (0:ℝ)<logScale := by norm_num [logScale]
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlo' : (lo:ℝ)*(logTwo.bounds.2:ℝ)≤(logThree.bounds.1:ℝ) := by
    exact_mod_cast hlo
  have hhi' : (logThree.bounds.2:ℝ)≤(hi:ℝ)*(logTwo.bounds.1:ℝ) := by
    exact_mod_cast hhi
  unfold criticalQ
  constructor
  · refine (le_div_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤lo := by exact_mod_cast hlo₀
    exact (mul_le_mul_of_nonneg_left h₂.2 hnonneg).trans
      ((by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hlo' hS.le) :
        (lo:ℝ)*((logTwo.bounds.2:ℝ)/logScale)≤
          (logThree.bounds.1:ℝ)/logScale) |>.trans h₃.1
  · refine (div_le_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤hi := by exact_mod_cast hhi₀
    exact h₃.2.trans (((by simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hhi' hS.le) :
        (logThree.bounds.2:ℝ)/logScale≤
          (hi:ℝ)*((logTwo.bounds.1:ℝ)/logScale)).trans
      (mul_le_mul_of_nonneg_left h₂.1 hnonneg))

theorem criticalQ_rational_bounds :
    ((39624/25000:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((396241/250000:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem criticalQ_tight_rational_bounds :
    ((780239/492276:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((301994/190537:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

def rayPoint {R : Type*} [One R] (main : Fin 3) (x y : R) : Fin 3 → R :=
  ![![1,x,y],![x,1,y],![x,y,1]] main

private theorem rayPoint_zero {R : Type*} [One R] (x y : R) : rayPoint 0 x y=![1,x,y] := rfl
private theorem rayPoint_one {R : Type*} [One R] (x y : R) : rayPoint 1 x y=![x,1,y] := rfl
private theorem rayPoint_two {R : Type*} [One R] (x y : R) : rayPoint 2 x y=![x,y,1] := rfl

theorem ray_normalize (v : Fin 3 → ℝ) (h : v≠0) :
    ∃ (t : ℝ) (main : Fin 3) (x y : ℝ), |x|≤1 ∧ |y|≤1 ∧ v=t • rayPoint main x y := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hmax (k : Fin 3) : |v k|≤|v j| := hj k (Finset.mem_univ k)
  have ht : v j≠0 := by
    intro he
    apply h
    funext k
    have H := hmax k
    rw [he,abs_zero] at H
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  have hratio (k : Fin 3) : |v k/v j|≤1 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ht),one_mul]
    exact hmax k
  fin_cases j
  · refine ⟨v 0,0,v 1/v 0,v 2/v 0,hratio 1,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_zero,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 0≠0 from ht),mul_comm (v 0)]
  · refine ⟨v 1,1,v 0/v 1,v 2/v 1,hratio 0,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_one,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 1≠0 from ht),mul_comm (v 1)]
  · refine ⟨v 2,2,v 0/v 2,v 1/v 2,hratio 0,hratio 1,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_two,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 2≠0 from ht),mul_comm (v 2)]

def RayBudget (q : ℝ) (w : Fin 4 → ℝ) (a x : Fin 3 → ℝ) (h : ℝ) : Prop :=
  (∑ i,w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2))≤
    ∑ j,a j * moment q (x j)

private theorem signCenters_mul (t x y z : ℝ) (i : Fin 4) :
    signCenters (t*x) (t*y) (t*z) i = t*signCenters x y z i := by
  fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem RayBudget.scale {q : ℝ} {w : Fin 4 → ℝ} {a x : Fin 3 → ℝ} {h : ℝ}
    (H : RayBudget q w a x h) (t : ℝ) : RayBudget q w a (t • x) (t*h) := by
  have moment_mul (s : ℝ) : moment q (t*s)=|t|^q*moment q s := by
    rw [moment,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),moment]
  unfold RayBudget at H ⊢
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [signCenters_mul,← mul_sub,mul_div_assoc,moment_mul]
  have reorder (a b : ℝ) : a*(|t|^q*b)=|t|^q*(a*b) := by ring
  simp_rw [reorder,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (abs_nonneg _) _)

theorem scalarBudget_of_charts {q : ℝ} {w : Fin 4 → ℝ} {a : Fin 3 → ℝ} {cap : ℝ}
    (hq : 0<q) (ha : ∀ j,0≤a j) (hs : ∑ j,a j≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h, RayBudget q w a (rayPoint main x y) h) :
    ScalarBudget q w cap := by
  refine ⟨a,ha,hs,?_⟩
  intro v
  by_cases h : v=0
  · subst v
    refine ⟨0,?_⟩
    have hc : signCenters (0:ℝ) 0 0=0 := by
      funext i
      fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
    simp [hc,moment,Real.zero_rpow hq.ne']
  obtain ⟨t,main,x,y,hx,hy,he⟩ := ray_normalize v h
  obtain ⟨u,hu⟩ := charts main x y hx hy
  exact ⟨t*u,he.symm ▸ hu.scale t⟩

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure RayRectangle where
  horizontal : RatInterval
  vertical : RatInterval

private def RatInterval.midpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2
def RatInterval.radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2
private def RatInterval.half (r : RatInterval) (right : Bool) : RatInterval :=
  if right then ⟨r.midpoint,r.hi⟩ else ⟨r.lo,r.midpoint⟩

def RayRectangle.root : RayRectangle := ⟨⟨-1,1⟩,⟨-1,1⟩⟩

def RayRectangle.half (r : RayRectangle) (vertical right : Bool) : RayRectangle :=
  if vertical then ⟨r.horizontal,r.vertical.half right⟩ else ⟨r.horizontal.half right,r.vertical⟩

private theorem RatInterval.centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-(r.midpoint:ℝ)|≤(r.radius:ℝ) := by
  obtain ⟨h0,h1⟩ := hx
  rw [abs_le, RatInterval.radius, RatInterval.midpoint]
  push_cast
  constructor <;> linarith only [h0,h1]

private theorem RatInterval.half_covers {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    ∃ right, (r.half right).Contains x := by
  obtain ⟨h0,h1⟩ := hx
  rcases le_or_gt x (r.midpoint:ℝ) with h | h
  · exact ⟨false,h0,h⟩
  · exact ⟨true,h.le,h1⟩

theorem RayRectangle.half_covers {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (axis : Bool) :
    ∃ side, (r.half axis side).horizontal.Contains x ∧ (r.half axis side).vertical.Contains y := by
  cases axis
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hx
    exact ⟨side,hs,hy⟩
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hy
    exact ⟨side,hx,hs⟩


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CubePower (lo hi : ℚ) where
  base : ℚ
  cert : PowerIntervalCertificate
  valid : cert.Valid base lo hi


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

theorem signedMoment_sub_bound {q x y : ℝ} (hq : 1<q) (hq' : q≤2) (hxy : x≤y) :
    signedMoment q y-signedMoment q x≤2^(2-q)*(y-x)^(q-1) := by
  have hs : 0≤q-1 := sub_nonneg.mpr hq.le
  have hs' : q-1≤1 := by linarith only [hq']
  have hxyn : 0≤y-x := sub_nonneg.mpr hxy
  have hC : (1:ℝ)≤(2:ℝ)^(2-q) := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hq')
  have hconst : (y-x)^(q-1)≤(2:ℝ)^(2-q)*(y-x)^(q-1) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hxyn _) hC
  unfold signedMoment
  by_cases hx : 0≤x
  · rw [if_pos hx,if_pos (hx.trans hxy)]
    have H := Real.rpow_add_le_add_rpow hxyn hx hs hs'
    rw [sub_add_cancel] at H
    exact (sub_le_iff_le_add.mpr (by simpa [add_comm] using H)).trans hconst
  by_cases hy : 0≤y
  · rw [if_neg hx,if_pos hy,sub_neg_eq_add]
    have huv : 0≤-x := neg_nonneg.mpr (le_of_not_ge hx)
    have hhalf : (0:ℝ)≤1/2 := by norm_num
    have hJ := (Real.concaveOn_rpow hs hs').2
      (show y∈Ici 0 from hy) (show -x∈Ici 0 from huv)
      hhalf hhalf (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at hJ
    rw [show (1/2:ℝ)*y+1/2 * -x=(y-x)/2 by ring,
      Real.div_rpow hxyn (by norm_num)] at hJ
    have H : (2:ℝ)/2^(q-1)=2^(2-q) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
      rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
      ring
    calc
      _ ≤ 2*((y-x)^(q-1)/2^(q-1)) := by linarith only [hJ]
      _ = _ := by rw [←H]; ring
  · rw [if_neg hx,if_neg hy,sub_neg_eq_add]
    have hyn : 0≤-y := neg_nonneg.mpr (le_of_not_ge hy)
    have H := Real.rpow_add_le_add_rpow hxyn hyn hs hs'
    rw [show y-x+ -y= -x by ring] at H
    exact (by linarith only [H] : -(-y)^(q-1)+(-x)^(q-1)≤(y-x)^(q-1)).trans hconst

/-- Sharp uniform Jensen-gap bound for powers between one and two. -/
theorem moment_jensen_gap {q a b θ : ℝ} (hq : 1<q) (hq' : q≤2)
    (hθ : 0≤θ) (hθ' : θ≤1) (hab : a≤b) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)
      ≤ 4*θ*(1-θ)*moment q ((b-a)/2) := by
  let L := b-a
  let m := θ*a+(1-θ)*b
  let C := θ*(1-θ)*2^(2-q)*L^q
  let f := fun t : ℝ =>
    C*t^q-θ*moment q (m-(1-θ)*L*t)-(1-θ)*moment q (m+θ*L*t)+moment q m
  have hL : 0≤L := sub_nonneg.mpr hab
  have hW : 0≤1-θ := sub_nonneg.mpr hθ'
  have hd (t : ℝ) :
      HasDerivAt f (C*(q*t^(q-1))-θ*(1-θ)*L*q*
        (signedMoment q (m+θ*L*t)-signedMoment q (m-(1-θ)*L*t))) t := by
    have h₁ : HasDerivAt (fun s : ℝ => m-(1-θ)*L*s) (-(1-θ)*L) t := by
      have H := (((hasDerivAt_id t).const_mul ((1-θ)*L)).neg).const_add m
      simpa only [id_eq,Pi.neg_apply,mul_one,sub_eq_add_neg,neg_mul] using H
    have h₂ : HasDerivAt (fun s : ℝ => m+θ*L*s) (θ*L) t := by
      simpa only [id_eq,one_mul,mul_one,add_comm] using
        (((hasDerivAt_id t).const_mul (θ*L)).add_const m)
    have hR := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hA := ((hasDerivAt_moment hq _).comp t h₁).const_mul θ
    have hB := ((hasDerivAt_moment hq _).comp t h₂).const_mul (1-θ)
    convert ((hR.sub hA).sub hB).add_const (moment q m) using 1 <;>
      first | rfl | ring
  have hmono : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0≤t := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have E : (m+θ*L*t)-(m-(1-θ)*L*t)=L*t := by ring
    have horder := sub_nonneg.mp (E.symm ▸ mul_nonneg hL ht')
    have H := signedMoment_sub_bound hq hq' horder
    rw [E,Real.mul_rpow hL ht'] at H
    have hfactor : 0≤θ*(1-θ)*L*q :=
      mul_nonneg (mul_nonneg (mul_nonneg hθ hW) hL) (by linarith only [hq])
    have hPow : L*L^(q-1)=L^q := by
      by_cases hz : L=0
      · simp [hz,Real.zero_rpow (by linarith only [hq] : q≠0)]
      · rw [mul_comm,← Real.rpow_add_one hz]
        congr 1
        ring
    rw [(hd t).deriv]
    refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left H hfactor).trans_eq ?_)
    dsimp [C]
    calc
      _ = θ*(1-θ)*2^(2-q)*q*(L*L^(q-1))*t^(q-1) := by ring
      _ = _ := by rw [hPow]; ring
  have H := hmono (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have h0 : f 0=0 := by
    simp [f,Real.zero_rpow (by linarith only [hq] : q≠0)]
    ring
  have ha : m-(1-θ)*L=a := by dsimp [m,L]; ring
  have hb : m+θ*L=b := by dsimp [m,L]; ring
  have HC : C=4*θ*(1-θ)*moment q (L/2) := by
    dsimp only [C]
    rw [moment,abs_of_nonneg (div_nonneg hL (by norm_num)),Real.div_rpow hL (by norm_num),
      Real.rpow_sub (by norm_num : (0:ℝ)<2),show (2:ℝ)^(2:ℝ)=4 by norm_num]
    ring
  rw [h0] at H
  simp only [f,Real.one_rpow,mul_one,ha,hb] at H
  rw [← show L=b-a from rfl,←HC]
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_sub_lower {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : -B≤x) (hy : y≤B) (hxy : x≤y) :
    (q-1)*B^(q-2)*(y-x)≤signedMoment q y-signedMoment q x := by
  let C := (q-1)*B^(q-2)
  have hpositive {s t : ℝ} (hs : 0≤s) (ht : t≤B) (hst : s≤t) :
      C*(t-s)≤t^(q-1)-s^(q-1) := by
    have mono : MonotoneOn (fun z : ℝ => z^(q-1)-C*z) (Icc 0 B) := by
      have hD (z : ℝ) (hz : 0<z) :
          HasDerivAt (fun z : ℝ => z^(q-1)-C*z) ((q-1)*z^(q-2)-C) z := by
        have H := (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne')).sub
          ((hasDerivAt_id z).const_mul C)
        convert H using 1 <;> first | rfl |
          simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
      refine monotoneOn_of_deriv_nonneg (f:=fun z : ℝ => z^(q-1)-C*z)
        (convex_Icc _ _) ?_ ?_ ?_
      · exact ((Real.continuous_rpow_const (sub_nonneg.mpr hq.le)).sub
          (continuous_const.mul continuous_id)).continuousOn
      · intro z hz
        rw [interior_Icc] at hz
        exact (hD z hz.1).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hD z hz.1).deriv]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hz.1 hz.2.le (sub_nonpos.mpr hq₂))
          (sub_nonneg.mpr hq.le))
    have H := mono ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst
    change s^(q-1)-C*s≤t^(q-1)-C*t at H
    linarith only [H]
  unfold signedMoment
  by_cases hx₀ : 0≤x
  · rw [if_pos hx₀,if_pos (hx₀.trans hxy)]
    exact hpositive hx₀ hy hxy
  · by_cases hy₀ : 0≤y
    · rw [if_neg hx₀,if_pos hy₀,sub_neg_eq_add]
      have H := hpositive (s:=0) le_rfl hy hy₀
      have G := hpositive (s:=0) le_rfl (neg_le.mp hx) (neg_nonneg.mpr (le_of_not_ge hx₀))
      rw [Real.zero_rpow (sub_ne_zero.mpr hq.ne')] at H G
      linarith only [H,G]
    · rw [if_neg hx₀,if_neg hy₀,sub_neg_eq_add]
      have H := hpositive (neg_nonneg.mpr (le_of_not_ge hy₀)) (neg_le.mp hx) (neg_le_neg hxy)
      linarith only [H]

/-- The sum of two power moments gains the quadratic Jensen gap on a bounded interval. -/
theorem moment_jensen_gap_lower {q B a b θ : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (ha : |a|≤B) (hb : |b|≤B) (hθ : 0≤θ) (hθ₁ : θ≤1) :
    q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2≤
      θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => moment q x-C*x^2
  have hd (x : ℝ) : HasDerivAt f (q*signedMoment q x-(2*C)*x) x := by
    have H := (hasDerivAt_moment hq x).sub (((hasDerivAt_id x).pow 2).const_mul C)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Icc (-B) B)) := by
    intro x hx y hy hxy
    rw [(hd x).deriv,(hd y).deriv]
    have H := signedMoment_sub_lower hq hq₂ hB (interior_subset hx).1 (interior_subset hy).2 hxy
    have H' := mul_le_mul_of_nonneg_left H (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H']
  have HF := H.convexOn_of_deriv (convex_Icc (-B) B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 (abs_le.mp ha) (abs_le.mp hb) hθ (sub_nonneg.mpr hθ₁)
    (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change C*θ*(1-θ)*(b-a)^2≤_
  linarith only [HH,E]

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

private theorem moment_jensen_gap_upper_of_positive {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B) (ha : B≤a) (hb : B≤b)
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => C*x^2-moment q x
  have hd (x : ℝ) : HasDerivAt f ((2*C)*x-q*signedMoment q x) x := by
    have H := (((hasDerivAt_id x).pow 2).const_mul C).sub (hasDerivAt_moment hq x)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Ici B)) := by
    intro x hx y hy hxy
    have h₀ : B≤x := interior_subset hx
    have h₁ : B≤y := interior_subset hy
    simp only [(hd x).deriv,(hd y).deriv,signedMoment,if_pos (hB.le.trans h₀),if_pos (hB.le.trans h₁)]
    have H := mul_le_mul_of_nonneg_left (rpow_sub_upper hq hq₂ hB h₀ hxy) (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H]
  have HF := H.convexOn_of_deriv (convex_Ici B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 ha hb hθ (sub_nonneg.mpr hθ₁) (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change _≤C*θ*(1-θ)*(b-a)^2
  linarith only [HH,E]

theorem moment_jensen_gap_upper_of_separation {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B))
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact moment_jensen_gap_upper_of_positive hq hq₂ hB ha hb hθ hθ₁
  · have H := moment_jensen_gap_upper_of_positive hq hq₂ hB (le_neg.mp ha) (le_neg.mp hb) hθ hθ₁
    have E : θ* -a+(1-θ)* -b= -(θ*a+(1-θ)*b) := by ring
    have G : (-b - -a)^2=(b-a)^2 := by ring
    simpa only [E,G,moment,abs_neg] using H


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def MomentGapBound (q a b bound : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    θ * moment q a + (1 - θ) * moment q b - moment q (θ*a + (1-θ)*b) ≤ bound

theorem momentGapBound_uniform {q a b bound : ℝ}
    (hq : 1 < q) (hq₂ : q ≤ 2) (hab : a ≤ b)
    (hbound : moment q ((b-a)/2) ≤ bound) : MomentGapBound q a b bound := by
  intro θ hθ hθ₁
  apply (moment_jensen_gap hq hq₂ hθ hθ₁ hab).trans
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (by nlinarith [sq_nonneg (2*θ-1)])).trans hbound

theorem momentGapBound_separated {q B a b bound : ℝ}
    (hq : 1 < q) (hq₂ : q ≤ 2) (hB : 0 < B)
    (hs : (B ≤ a ∧ B ≤ b) ∨ (a ≤ -B ∧ b ≤ -B))
    (hbound : q*(q-1)/8 * B^(q-2) * (b-a)^2 ≤ bound) : MomentGapBound q a b bound := by
  intro θ hθ hθ₁
  apply (moment_jensen_gap_upper_of_separation hq hq₂ hB hs hθ hθ₁).trans
  have hK : 0 ≤ q*(q-1)/2 * B^(q-2) * (b-a)^2 := by positivity
  have hθb : θ*(1-θ) ≤ 1/4 := by nlinarith [sq_nonneg (2*θ-1)]
  calc
    _ = (q*(q-1)/2 * B^(q-2) * (b-a)^2) * (θ*(1-θ)) := by ring
    _ ≤ (q*(q-1)/2 * B^(q-2) * (b-a)^2) * (1/4) := mul_le_mul_of_nonneg_left hθb hK
    _ = q*(q-1)/8 * B^(q-2) * (b-a)^2 := by ring
    _ ≤ bound := hbound

private theorem on_segment {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = θ*a + (1-θ)*b := by
  by_cases he : a = b
  · have hx := le_antisymm (he ▸ ha) hb
    exact ⟨0, le_rfl, zero_le_one, by simp [← hx]⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  refine ⟨(b-x)/(b-a), div_nonneg (sub_nonneg.mpr hb) hd.le, (div_le_one hd).mpr ?_, ?_⟩
  · linarith
  · field_simp [hd.ne']
    ring

theorem affineMomentResidual_segment {n : ℕ} {q a b x ax c error : ℝ}
    (w offset slope : Fin n → ℝ) (hq : 1 ≤ q) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax)
    (hgap : MomentGapBound q a b error) (ha : a ≤ x) (hb : x ≤ b) :
    let R := fun y => (∑ i, w i * moment q (offset i + slope i * y)) - (c + ax * moment q y)
    R x ≤ max (R a) (R b) + ax * error := by
  obtain ⟨θ,hθ,hθ₁,hx⟩ := on_segment ha hb
  have ht : 0 ≤ 1-θ := sub_nonneg.mpr hθ₁
  have hj := mul_le_mul_of_nonneg_left (hgap θ hθ hθ₁) hax
  rw [← hx] at hj
  have hsum : ∑ i, w i * moment q (offset i + slope i * x) ≤
      θ*(∑ i, w i * moment q (offset i + slope i * a)) +
      (1-θ)*(∑ i, w i * moment q (offset i + slope i * b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have H := (moment_convex hq).2 (mem_univ (offset i + slope i*a))
      (mem_univ (offset i + slope i*b)) hθ ht (by ring : θ+(1-θ)=1)
    simp only [smul_eq_mul] at H
    have he : offset i + slope i*x = θ*(offset i+slope i*a) + (1-θ)*(offset i+slope i*b) := by
      rw [hx]
      ring
    rw [← he] at H
    simpa only [mul_add, mul_left_comm (w i)] using mul_le_mul_of_nonneg_left H (hw i)
  dsimp only
  let A := (∑ i, w i * moment q (offset i + slope i * a)) - (c + ax * moment q a)
  let B := (∑ i, w i * moment q (offset i + slope i * b)) - (c + ax * moment q b)
  have hmax := add_le_add (mul_le_mul_of_nonneg_left (le_max_left A B) hθ)
    (mul_le_mul_of_nonneg_left (le_max_right A B) ht)
  change _ ≤ max A B + _
  dsimp only [A, B] at hmax
  linarith only [hmax, hsum, hj]

theorem affineMomentResidual_rectangle {n : ℕ} {q a b c d x y k ax ay ex ey cap : ℝ}
    (w offset sx sy : Fin n → ℝ) (hq : 1 ≤ q) (hw : ∀ i, 0 ≤ w i)
    (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hgx : MomentGapBound q a b ex) (hgy : MomentGapBound q c d ey)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i * moment q (offset i + sx i*u + sy i*v)) -
      (k + ax * moment q u + ay * moment q v)
    R a c ≤ cap → R a d ≤ cap → R b c ≤ cap → R b d ≤ cap →
    R x y ≤ cap + ax * ex + ay * ey := by
  dsimp only
  intro hAC hAD hBC hBD
  have hY (u : ℝ) := affineMomentResidual_segment w (fun i => offset i + sx i*u) sy
    hq hw hay (c:=k+ax*moment q u) hgy hc hd
  have hA := (hY a).trans (add_le_add (max_le hAC hAD) (le_refl (ay*ey)))
  have hB := (hY b).trans (add_le_add (max_le hBC hBD) (le_refl (ay*ey)))
  have hX := affineMomentResidual_segment w (fun i => offset i + sy i*y) sx
    hq hw hax (c:=k+ay*moment q y) hgx ha hb
  dsimp only at hX
  have h (u : ℝ) : (∑ i, w i * moment q (offset i + sy i*y + sx i*u)) -
      (k+ay*moment q y+ax*moment q u) =
      (∑ i, w i * moment q (offset i + sx i*u + sy i*y)) -
      (k+ax*moment q u+ay*moment q y) := by simp only [add_right_comm]
  rw [h x, h a, h b] at hX
  exact hX.trans ((add_le_add (max_le hA hB) (le_refl (ax*ex))).trans_eq (by ring))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerChart where
  offsets : Fin 4 → ℚ
  horizontal : Fin 4 → ℚ
  vertical : Fin 4 → ℚ

structure CornerProfile where
  weight : Fin 4 → ℚ
  constant : ℚ
  horizontal : ℚ
  vertical : ℚ

def CornerProfile.Nonneg (p : CornerProfile) : Prop :=
  (∀ i, 0 ≤ p.weight i) ∧ 0 ≤ p.horizontal ∧ 0 ≤ p.vertical

instance (p : CornerProfile) : Decidable p.Nonneg := by
  unfold CornerProfile.Nonneg
  infer_instance

noncomputable def CornerChart.residual (form : CornerChart) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ) * moment q ((form.offsets i:ℝ) + (form.horizontal i:ℝ)*x +
    (form.vertical i:ℝ)*y)) - ((p.constant:ℝ) + (p.horizontal:ℝ)*moment q x + (p.vertical:ℝ)*moment q y)

structure CornerPoint (lo hi : ℚ) where
  first : CubePower lo hi
  second : CubePower lo hi
  shifted : Fin 4 → CubePower lo hi

def CornerPoint.Matches {lo hi : ℚ} (point : CornerPoint lo hi) (form : CornerChart) (a b : ℚ) : Prop :=
  |a| = point.first.base ∧ |b| = point.second.base ∧
    ∀ i, |form.offsets i + form.horizontal i*a + form.vertical i*b| = (point.shifted i).base

instance {lo hi : ℚ} (point : CornerPoint lo hi) (form : CornerChart) (a b : ℚ) :
    Decidable (point.Matches form a b) := by
  unfold CornerPoint.Matches
  infer_instance

def CornerPoint.upper {lo hi : ℚ} (point : CornerPoint lo hi) (p : CornerProfile) : ℚ :=
  (∑ i, p.weight i * (point.shifted i).cert.values.hi) -
    (p.constant + p.horizontal * point.first.cert.values.lo + p.vertical * point.second.cert.values.lo)

theorem CubePower.contains_moment {lo hi t : ℚ} (p : CubePower lo hi) (hmatch : |t|=p.base)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    p.cert.values.Contains (moment q (t:ℝ)) := by
  have h := PowerIntervalCertificate.sound p.valid hlo hl hh
  rwa [← hmatch, Rat.cast_abs] at h

theorem CubePower.upper_rpow {lo hi t : ℚ} (p : CubePower lo hi) (hmatch : t=p.base)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    (t:ℝ)^q ≤ (p.cert.values.hi:ℝ) := by
  rw [hmatch]
  exact (PowerIntervalCertificate.sound p.valid hlo hl hh).2

theorem CornerPoint.sound {lo hi a b : ℚ} (point : CornerPoint lo hi) (form : CornerChart)
    (p : CornerProfile) (hmatch : point.Matches form a b) (hp : p.Nonneg)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    form.residual p q (a:ℝ) (b:ℝ) ≤ (point.upper p:ℝ) := by
  have hex := (point.first.contains_moment hmatch.1 hlo hl hh).1
  have hey := (point.second.contains_moment hmatch.2.1 hlo hl hh).1
  have hsum : ∑ i, (p.weight i:ℝ) * moment q ((form.offsets i:ℝ) + (form.horizontal i:ℝ)*a +
      (form.vertical i:ℝ)*b) ≤ ∑ i, (p.weight i:ℝ) * ((point.shifted i).cert.values.hi:ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have h := ((point.shifted i).contains_moment (hmatch.2.2 i) hlo hl hh).2
    push_cast at h
    exact mul_le_mul_of_nonneg_left h (by exact_mod_cast hp.1 i)
  unfold CornerChart.residual CornerPoint.upper
  push_cast
  refine sub_le_sub hsum (add_le_add (add_le_add (le_refl _) ?_) ?_)
  · exact mul_le_mul_of_nonneg_left hex (by exact_mod_cast hp.2.1)
  · exact mul_le_mul_of_nonneg_left hey (by exact_mod_cast hp.2.2)

theorem momentGapBound_rational_uniform {lo hi a b : ℚ} {q : ℝ}
    (pow : CubePower lo hi) (ha : a ≤ b) (hm : |(b-a)/2| = pow.base)
    (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ))
    (hq : 1 < q) (hq₂ : q ≤ 2) : MomentGapBound q (a:ℝ) (b:ℝ) pow.cert.values.hi := by
  apply momentGapBound_uniform hq hq₂ (by exact_mod_cast ha)
  have h := (pow.contains_moment hm hlo hl hh).2
  push_cast at h
  exact h

def cornerSeparatedError (hi a b powerCap : ℚ) : ℚ := hi*(hi-1)/8 * powerCap * (b-a)^2

theorem momentGapBound_rational_separated {lo hi a b B : ℚ} {q : ℝ}
    (pow : CubePower (2-hi) (2-lo)) (hB : 0 < B) (hm : 1/B=pow.base)
    (hSep : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B)) (hhi : hi<2)
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q) (hq₂ : q ≤ 2) :
    MomentGapBound q (a:ℝ) (b:ℝ) (cornerSeparatedError hi a b pow.cert.values.hi:ℝ) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hs : ((B:ℝ)≤a ∧ (B:ℝ)≤b) ∨ ((a:ℝ)≤ -(B:ℝ) ∧ (b:ℝ)≤ -(B:ℝ)) := by
    rcases hSep with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
    · exact Or.inr ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have hp := pow.upper_rpow hm (sub_pos.mpr hhi) (q:=2-q) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hp
  rw [one_div, Real.inv_rpow hB'.le, ← Real.rpow_neg hB'.le, neg_sub] at hp
  apply momentGapBound_separated hq hq₂ hB' hs
  unfold cornerSeparatedError
  push_cast
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hhi₁ : (1:ℝ) < hi := hq.trans_le hh
  have hhi₀ : (0:ℝ) < hi := zero_lt_one.trans hhi₁
  gcongr

def CornerCheck (form : CornerChart) (profiles : List CornerProfile) (q : ℝ) (rect : RayRectangle) : Prop :=
  ∀ x y : ℝ, rect.horizontal.Contains x → rect.vertical.Contains y →
    profiles.Forall (fun p => form.residual p q x y ≤ 0)

def CornerCellMargin {lo hi : ℚ} (p00 p01 p10 p11 : CornerPoint lo hi) (p : CornerProfile)
    (ex ey : ℚ) : ℚ :=
  max (max (p00.upper p) (p01.upper p)) (max (p10.upper p) (p11.upper p)) +
    p.horizontal * ex + p.vertical * ey

theorem cornerCheck_leaf {lo hi : ℚ} {q : ℝ} {form : CornerChart} {profiles : List CornerProfile}
    (rect : RayRectangle) (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 ≤ q)
    (p00 p01 p10 p11 : CornerPoint lo hi)
    (m00 : p00.Matches form rect.horizontal.lo rect.vertical.lo)
    (m01 : p01.Matches form rect.horizontal.lo rect.vertical.hi)
    (m10 : p10.Matches form rect.horizontal.hi rect.vertical.lo)
    (m11 : p11.Matches form rect.horizontal.hi rect.vertical.hi)
    {ex ey : ℚ} (hgx : MomentGapBound q rect.horizontal.lo rect.horizontal.hi ex)
    (hgy : MomentGapBound q rect.vertical.lo rect.vertical.hi ey)
    (hp : profiles.Forall (fun p => p.Nonneg))
    (hm : profiles.Forall (fun p => CornerCellMargin p00 p01 p10 p11 p ex ey ≤ 0)) :
    CornerCheck form profiles q rect := by
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have b00 := p00.sound form p m00 hn hlo hl hh
  have b01 := p01.sound form p m01 hn hlo hl hh
  have b10 := p10.sound form p m10 hn hlo hl hh
  have b11 := p11.sound form p m11 hn hlo hl hh
  let cap := max (max (p00.upper p:ℝ) (p01.upper p:ℝ)) (max (p10.upper p:ℝ) (p11.upper p:ℝ))
  have margin : (CornerCellMargin p00 p01 p10 p11 p ex ey:ℝ) ≤ 0 := by
    exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem
  unfold CornerCellMargin at margin
  push_cast at margin
  have hc := affineMomentResidual_rectangle (fun i => (p.weight i:ℝ)) (fun i => (form.offsets i:ℝ))
    (fun i => (form.horizontal i:ℝ)) (fun i => (form.vertical i:ℝ)) hq
    (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hgx hgy hx.1 hx.2 hy.1 hy.2 (k:=(p.constant:ℝ))
    (b00.trans ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ cap))
    (b01.trans ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ cap))
    (b10.trans ((le_max_left _ _).trans (le_max_right _ _) : _ ≤ cap))
    (b11.trans ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ cap))
  exact hc.trans margin

theorem cornerCheck_split {form : CornerChart} {profiles : List CornerProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : CornerCheck form profiles q (rect.half axis false))
    (h1 : CornerCheck form profiles q (rect.half axis true)) : CornerCheck form profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'

theorem momentGapBound_cast_interval {q : ℝ} {bound a b : ℚ} {r : RatInterval}
    (hlo : r.lo=a) (hhi : r.hi=b) (h : MomentGapBound q (a:ℝ) (b:ℝ) bound) :
    MomentGapBound q (r.lo:ℝ) (r.hi:ℝ) bound := by
  rwa [hlo,hhi]

def chartHorizontal (main : Fin 3) : Fin 3 := ![1,0,0] main
def chartVertical (main : Fin 3) : Fin 3 := ![2,2,1] main

def cornerChartOf (main : Fin 3) (shift : Fin 3 → ℚ) : CornerChart :=
  let signs : Fin 4 → Fin 3 → ℚ := ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]
  let entry k i := (signs i k - shift k)/2
  ⟨entry main, entry (chartHorizontal main), entry (chartVertical main)⟩

def cornerProfileOf (main : Fin 3) (w : Fin 4 → ℚ) (a : Fin 3 → ℚ) : CornerProfile :=
  ⟨w,a main,a (chartHorizontal main),a (chartVertical main)⟩

noncomputable def cornerShift (main : Fin 3) (shift : Fin 3 → ℚ) (x y : ℝ) : ℝ :=
  (shift main:ℝ)+(shift (chartHorizontal main):ℝ)*x+(shift (chartVertical main):ℝ)*y

theorem rayBudget_of_corner {main : Fin 3} {shift : Fin 3 → ℚ} {w : Fin 4 → ℚ} {a : Fin 3 → ℚ}
    {q x y : ℝ} (h : (cornerChartOf main shift).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y) (cornerShift main shift x y) := by
  have hx (i : Fin 4) :
      ((cornerChartOf main shift).offsets i:ℝ) + ((cornerChartOf main shift).horizontal i:ℝ)*x +
        ((cornerChartOf main shift).vertical i:ℝ)*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i -
        cornerShift main shift x y)/2 := by
    fin_cases main <;> fin_cases i <;> simp [cornerChartOf, cornerShift, chartHorizontal, chartVertical,
      signCenters, rayPoint, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ, chartHorizontal, chartVertical, rayPoint, moment,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  unfold CornerChart.residual at h
  simp_rw [hx] at h
  have H := sub_nonpos.mp h
  change _ ≤ (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y at H
  rwa [hy] at H


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamLowBoxChart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(-559185/1048576:ℚ), (178735/4194304:ℚ), (32867/2097152:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(43/160:ℚ), (39/160:ℚ), (39/160:ℚ), (39/160:ℚ)] ![(333366723/1000000000:ℚ), (13332601/40000000:ℚ), (83329563/250000000:ℚ)],
  cornerProfileOf 1 ![(43/160:ℚ), (43/160:ℚ), (37/160:ℚ), (37/160:ℚ)] ![(82956159/250000000:ℚ), (13371129/40000000:ℚ), (333897139/1000000000:ℚ)],
  cornerProfileOf 1 ![(43/160:ℚ), (43/160:ℚ), (43/160:ℚ), (31/160:ℚ)] ![(332052297/1000000000:ℚ), (166202189/500000000:ℚ), (13421733/40000000:ℚ)],
  cornerProfileOf 1 ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)] ![(333186949/1000000000:ℚ), (83452073/250000000:ℚ), (333004759/1000000000:ℚ)],
  cornerProfileOf 1 ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)] ![(329016593/1000000000:ℚ), (167819649/500000000:ℚ), (335344109/1000000000:ℚ)],
  cornerProfileOf 1 ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)] ![(330226273/1000000000:ℚ), (166213041/500000000:ℚ), (67469529/200000000:ℚ)]
]

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (6544045/8388608:ℚ) (6746397110616,6746397110637) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (10233171/8388608:ℚ) (13702963089202,13702963089234) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (279985/524288:ℚ) (3699989564132,3699989564160) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (542129/524288:ℚ) (10544690065367,10544690065374) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (506447/524288:ℚ) (9466046619060,9466046619067) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3328523/8388608:ℚ) (2310655964909,2310655964934) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (9254389/8388608:ℚ) (11684525839808,11684525839823) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (7522827/8388608:ℚ) (8414286307014,8414286307027) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (632119/4194304:ℚ) (498173978256,498173978269) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2729271/4194304:ℚ) (5060867955102,5060867955129) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3562185/4194304:ℚ) (7718933818410,7718933818426) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (113001/8388608:ℚ) (10843190280,10843190284) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (8275607/8388608:ℚ) (9787336144035,9787336144040) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (8501609/8388608:ℚ) (10214346280708,10214346280712) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw16,pw17,pw18]⟩

private def pw19 := cornerPower qLo qHi (487821/2097152:ℚ) (991135941603,991135941621) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (560755/2097152:ℚ) (1236071309761,1236071309781) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (1536397/2097152:ℚ) (6107024052718,6107024052741) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1609331/2097152:ℚ) (6572851626413,6572851626434) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def pw23 := cornerPower qLo qHi (6895235/16777216:ℚ) (2443057706910,2443057706936) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (19478147/16777216:ℚ) (12669210204489,12669210204512) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (14076285/16777216:ℚ) (7571385952028,7571385952045) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (2871999/8388608:ℚ) (1828904611188,1828904611212) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (7066303/8388608:ℚ) (7619457082979,7619457082996) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (7613761/8388608:ℚ) (8576061401912,8576061401924) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (4969151/8388608:ℚ) (4360811489704,4360811489731) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (3679713/16777216:ℚ) (902939765103,902939765121) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (16262625/16777216:ℚ) (9518239949219,9518239949225) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (13097503/16777216:ℚ) (6754089017453,6754089017474) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (7874017/16777216:ℚ) (3015105383056,3015105383083) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-3/4:ℚ) pw36.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw37.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw37 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001000 : CornerCheck form profiles criticalQ box_001000 :=
  cornerCheck_leaf box_001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001001 : RayRectangle := box_00100.half false true

private def pw38 := cornerPower qLo qHi (464191/16777216:ℚ) (33930611320,33930611324) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (13047103/16777216:ℚ) (6712941989353,6712941989374) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (12118721/16777216:ℚ) (5971772710716,5971772710740) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8852799/16777216:ℚ) (3630380395121,3630380395149) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw38,pw39,pw40,pw41]⟩

private def gap4Cap : ℚ := cornerSeparatedError qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001001 : CornerCheck form profiles criticalQ box_001001 :=
  cornerCheck_leaf box_001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half true false

private def box_00101000 : RayRectangle := box_0010100.half false false

private def pw42 := cornerPower qLo qHi (11726185/33554432:ℚ) (1889369843295,1889369843319) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (41086313/33554432:ℚ) (13784567323858,13784567323891) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (26022551/33554432:ℚ) (6683748552918,6683748552939) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw42,pw43,pw44,pw42]⟩

private def pw45 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (2643737/8388608:ℚ) (1603933055392,1603933055415) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (8935193/8388608:ℚ) (11052237817381,11052237817392) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (6793447/8388608:ℚ) (7158431880720,7158431880739) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (3692313/8388608:ℚ) (2723535307887,2723535307914) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw45,pw13,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (8510663/33554432:ℚ) (1136843656392,1136843656411) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (37870791/33554432:ℚ) (12114259916652,12114259916671) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (25043769/33554432:ℚ) (6289703797414,6289703797437) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (12704967/33554432:ℚ) (2145360603502,2145360603527) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw45,pw35,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-7/8:ℚ) pw55.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101000 : CornerCheck form profiles criticalQ box_00101000 :=
  cornerCheck_leaf box_00101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_00101001 : RayRectangle := box_0010100.half false true

private def pw57 := cornerPower qLo qHi (5295141/33554432:ℚ) (535873616196,535873616209) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (34655269/33554432:ℚ) (10524953743228,10524953743234) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (24064987/33554432:ℚ) (5904567083982,5904567084006) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (13683749/33554432:ℚ) (2413159966683,2413159966709) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw26,pw35,![pw57,pw58,pw59,pw60]⟩

private def gap7Cap : ℚ := cornerSeparatedError qHi (-7/8:ℚ) (-3/4:ℚ) pw36.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101001 : CornerCheck form profiles criticalQ box_00101001 :=
  cornerCheck_leaf box_00101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt12 pt8 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0010100 : CornerCheck form profiles criticalQ box_0010100 :=
  cornerCheck_split box_0010100 false check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half true true

private def box_00101010 : RayRectangle := box_0010101.half true false

private def box_001010100 : RayRectangle := box_00101010.half false false

private def box_0010101000 : RayRectangle := box_001010100.half false false

private def box_00101010000 : RayRectangle := box_0010101000.half true false

private def pw61 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (44840455/134217728:ℚ) (1759284828634,1759284828658) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (166475271/134217728:ℚ) (14068803076638,14068803076673) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (101960185/134217728:ℚ) (6468272928360,6468272928382) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw62,pw63,pw64,pw62]⟩

private def pw65 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1264803/4194304:ℚ) (1495580695084,1495580695106) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (4934819/4194304:ℚ) (12939464397893,12939464397918) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (3191645/4194304:ℚ) (6485621640722,6485621640744) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (1526947/4194304:ℚ) (2015865204620,2015865204644) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw65,pw35,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (38409411/134217728:ℚ) (1376497359906,1376497359927) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (160044227/134217728:ℚ) (13217182613528,13217182613556) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (100002621/134217728:ℚ) (6272550543631,6272550543654) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (46798019/134217728:ℚ) (1882560896749,1882560896773) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw65,pw61,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-15/16:ℚ) pw75.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw75 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap9Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-3/32:ℚ) pw77.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw77 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101010000 : CornerCheck form profiles criticalQ box_00101010000 :=
  cornerCheck_leaf box_00101010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_00101010001 : RayRectangle := box_0010101000.half true true

private def pw78 := cornerPower qLo qHi (21388085/67108864:ℚ) (1632657038120,1632657038143) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (84302645/67108864:ℚ) (14355174209276,14355174209314) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (49915083/67108864:ℚ) (6255414584828,6255414584851) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw54,![pw78,pw79,pw80,pw78]⟩

private def pw81 := cornerPower qLo qHi (18172563/67108864:ℚ) (1261100810115,1261100810135) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (81087123/67108864:ℚ) (13497071413184,13497071413215) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (48936301/67108864:ℚ) (6062117873164,6062117873187) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (22366867/67108864:ℚ) (1752653012109,1752653012133) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw65,pw54,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerSeparatedError qHi (-3/32:ℚ) (-1/16:ℚ) pw85.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw85 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101010001 : CornerCheck form profiles criticalQ box_00101010001 :=
  cornerCheck_leaf box_00101010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_0010101000 : CornerCheck form profiles criticalQ box_0010101000 :=
  cornerCheck_split box_0010101000 true check_00101010000 check_00101010001

private def box_0010101001 : RayRectangle := box_001010100.half false true

private def pw86 := cornerPower qLo qHi (14957041/67108864:ℚ) (926208442044,926208442061) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (77871601/67108864:ℚ) (12658648349449,12658648349472) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (47957519/67108864:ℚ) (5871069644294,5871069644318) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (23345649/67108864:ℚ) (1875761027175,1875761027199) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw45,pw54,![pw86,pw87,pw88,pw89]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (-15/16:ℚ) (-7/8:ℚ) pw55.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw85.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw85 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010101001 : CornerCheck form profiles criticalQ box_0010101001 :=
  cornerCheck_leaf box_0010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt18 pt12 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_001010100 : CornerCheck form profiles criticalQ box_001010100 :=
  cornerCheck_split box_001010100 false check_0010101000 check_0010101001

private def box_001010101 : RayRectangle := box_00101010.half false true

private def pw90 := cornerPower qLo qHi (8525997/67108864:ℚ) (380030613267,380030613279) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (71440557/67108864:ℚ) (11042195161676,11042195161686) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (45999955/67108864:ℚ) (5495794931741,5495794931766) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (25303213/67108864:ℚ) (2131096926033,2131096926058) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw26,pw54,![pw90,pw91,pw92,pw93]⟩

private theorem check_001010101 : CornerCheck form profiles criticalQ box_001010101 :=
  cornerCheck_leaf box_001010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt19 pt13 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_00101010 : CornerCheck form profiles criticalQ box_00101010 :=
  cornerCheck_split box_00101010 false check_001010100 check_001010101

private def box_00101011 : RayRectangle := box_0010101.half true true

private def box_001010110 : RayRectangle := box_00101011.half false false

private def box_0010101100 : RayRectangle := box_001010110.half true false

private def box_00101011000 : RayRectangle := box_0010101100.half false false

private def pw94 := cornerPower qLo qHi (40711885/134217728:ℚ) (1509554798836,1509554798858) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (170735309/134217728:ℚ) (14643669483391,14643669483432) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (97700147/134217728:ℚ) (6045196558842,6045196558865) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw74,![pw94,pw95,pw96,pw94]⟩

private def pw97 := cornerPower qLo qHi (34280841/134217728:ℚ) (1149476613968,1149476613988) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (164304265/134217728:ℚ) (13779118918402,13779118918435) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (95742583/134217728:ℚ) (5854347313627,5854347313652) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (42669449/134217728:ℚ) (1626205774126,1626205774148) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw65,pw74,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap13Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw101.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101011000 : CornerCheck form profiles criticalQ box_00101011000 :=
  cornerCheck_leaf box_00101011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_00101011001 : RayRectangle := box_0010101100.half false true

private def pw102 := cornerPower qLo qHi (27849797/134217728:ℚ) (826970220726,826970220742) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (157873221/134217728:ℚ) (12934141756032,12934141756058) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (93785019/134217728:ℚ) (5665767181013,5665767181038) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (44627013/134217728:ℚ) (1746030444110,1746030444134) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw45,pw74,![pw102,pw103,pw104,pw105]⟩

private theorem check_00101011001 : CornerCheck form profiles criticalQ box_00101011001 :=
  cornerCheck_leaf box_00101011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt22 pt19 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_0010101100 : CornerCheck form profiles criticalQ box_0010101100 :=
  cornerCheck_split box_0010101100 false check_00101011000 check_00101011001

private def box_0010101101 : RayRectangle := box_001010110.half true true

private def box_00101011010 : RayRectangle := box_0010101101.half false false

private def pw106 := cornerPower qLo qHi (2415475/8388608:ℚ) (1390051274710,1390051274731) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (10804083/8388608:ℚ) (14934277859741,14934277859784) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (5973133/8388608:ℚ) (5837642593265,5837642593290) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw106,pw107,pw108,pw106]⟩

private def pw109 := cornerPower qLo qHi (8054139/33554432:ℚ) (1041717517313,1041717517332) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (41608571/33554432:ℚ) (14063313469471,14063313469507) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (23403141/33554432:ℚ) (5649263290297,5649263290321) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (10151291/33554432:ℚ) (1503287746430,1503287746452) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw65,pw15,![pw109,pw110,pw111,pw112]⟩

private def gap14Cap : ℚ := pw76.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw76 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101011010 : CornerCheck form profiles criticalQ box_00101011010 :=
  cornerCheck_leaf box_00101011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_00101011011 : RayRectangle := box_0010101101.half false true

private def pw113 := cornerPower qLo qHi (3223189/16777216:ℚ) (731945558331,731945558347) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (20000405/16777216:ℚ) (13211818086129,13211818086156) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (11456875/16777216:ℚ) (5463174389714,5463174389740) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (5320341/16777216:ℚ) (1619763941796,1619763941818) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw45,pw15,![pw113,pw114,pw115,pw116]⟩

private theorem check_00101011011 : CornerCheck form profiles criticalQ box_00101011011 :=
  cornerCheck_leaf box_00101011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_0010101101 : CornerCheck form profiles criticalQ box_0010101101 :=
  cornerCheck_split box_0010101101 false check_00101011010 check_00101011011

private theorem check_001010110 : CornerCheck form profiles criticalQ box_001010110 :=
  cornerCheck_split box_001010110 true check_0010101100 check_0010101101

private def box_001010111 : RayRectangle := box_00101011.half false true

private def pw117 := cornerPower qLo qHi (403857/4194304:ℚ) (244902340822,244902340831) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (4598161/4194304:ℚ) (11568537779453,11568537779467) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2741871/4194304:ℚ) (5097949133727,5097949133753) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (1452433/4194304:ℚ) (1862188553391,1862188553415) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw26,pw15,![pw117,pw118,pw119,pw120]⟩

private def gap15Cap : ℚ := pw74.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw74 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001010111 : CornerCheck form profiles criticalQ box_001010111 :=
  cornerCheck_leaf box_001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt26 pt20 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_00101011 : CornerCheck form profiles criticalQ box_00101011 :=
  cornerCheck_split box_00101011 false check_001010110 check_001010111

private theorem check_0010101 : CornerCheck form profiles criticalQ box_0010101 :=
  cornerCheck_split box_0010101 true check_00101010 check_00101011

private theorem check_001010 : CornerCheck form profiles criticalQ box_001010 :=
  cornerCheck_split box_001010 true check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def pw121 := cornerPower qLo qHi (800047/8388608:ℚ) (241228073247,241228073256) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (7588561/8388608:ℚ) (8531115783812,8531115783824) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (4994351/8388608:ℚ) (4395914785536,4395914785563) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3394257/8388608:ℚ) (2383398315760,2383398315786) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw121,pw122,pw123,pw124]⟩

private def gap16Cap : ℚ := pw35.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001011 : CornerCheck form profiles criticalQ box_001011 :=
  cornerCheck_leaf box_001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt27 pt9 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw125 := cornerPower qLo qHi (343523/8388608:ℚ) (63167475634,63167475639) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3850781/8388608:ℚ) (2911113031071,2911113031098) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (6634979/8388608:ℚ) (6895583444813,6895583444833) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (5947933/8388608:ℚ) (5798655728778,5798655728802) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (2751331/16777216:ℚ) (569539451038,569539451052) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (9831581/16777216:ℚ) (4286824425276,4286824425303) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (11139939/16777216:ℚ) (5225584704892,5225584704918) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw129,pw130,pw131,pw130]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt9 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw132 := cornerPower qLo qHi (1135903/33554432:ℚ) (46715116564,46715116569) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (28224225/33554432:ℚ) (7601952465171,7601952465188) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (22107423/33554432:ℚ) (5161621313135,5161621313161) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (15641313/33554432:ℚ) (2982784549117,2982784549144) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (7566947/33554432:ℚ) (943626164755,943626164773) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (21793181/33554432:ℚ) (5045818703351,5045818703378) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (20149859/33554432:ℚ) (4456212220362,4456212220389) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (17598877/33554432:ℚ) (3595759088046,3595759088074) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw136,pw137,pw138,pw139]⟩

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_leaf box_0011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private def pw140 := cornerPower qLo qHi (18811/65536:ℚ) (1383064621652,1383064621673) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (46725/65536:ℚ) (5849523313151,5849523313175) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (35195/65536:ℚ) (3733032504394,3733032504422) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (30341/65536:ℚ) (2950592458068,2950592458095) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw140,pw141,pw142,pw143]⟩

private def gap17Cap : ℚ := pw54.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_leaf box_0011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt28 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw144 := cornerPower qLo qHi (5966853/16777216:ℚ) (1942639266770,1942639266795) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (6616059/16777216:ℚ) (2288148042616,2288148042642) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (10161157/16777216:ℚ) (4516812292170,4516812292197) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (10810363/16777216:ℚ) (4982679607010,4982679607036) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw144,pw145,pw146,pw147]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt30 pt5 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw148 := cornerPower qLo qHi (1089773/4194304:ℚ) (1181091732999,1181091733019) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (2055955/4194304:ℚ) (3230146548136,3230146548163) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (2662637/4194304:ℚ) (4866434837131,4866434837158) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (2580243/4194304:ℚ) (4629925768270,4629925768297) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (10782469/33554432:ℚ) (1654105805841,1654105805864) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (18577659/33554432:ℚ) (3917840617964,3917840617992) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (19171077/33554432:ℚ) (4118037136574,4118037136602) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw152,pw153,pw154,pw153]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt32 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def box_001111010 : RayRectangle := box_00111101.half true false

private def pw155 := cornerPower qLo qHi (17198179/67108864:ℚ) (1155621887069,1155621887088) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (45716381/67108864:ℚ) (5442193784817,5442193784842) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (38169699/67108864:ℚ) (4088718992279,4088718992307) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (33133469/67108864:ℚ) (3267295553747,3267295553775) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw54,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (23629223/67108864:ℚ) (1912001559506,1912001559530) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (39285337/67108864:ℚ) (4279745211281,4279745211308) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (36212135/67108864:ℚ) (3761384434151,3761384434179) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (35091033/67108864:ℚ) (3578494387851,3578494387879) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw35,pw54,![pw159,pw160,pw161,pw162]⟩

private theorem check_001111010 : CornerCheck form profiles criticalQ box_001111010 :=
  cornerCheck_leaf box_001111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_001111011 : RayRectangle := box_00111101.half true true

private def pw163 := cornerPower qLo qHi (6423377/16777216:ℚ) (2183431688647,2183431688672) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (10353839/16777216:ℚ) (4653316112941,4653316112968) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (8520529/16777216:ℚ) (3416799502075,3416799502102) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (8256687/16777216:ℚ) (3250631491389,3250631491417) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw163,pw164,pw165,pw166]⟩

private theorem check_001111011 : CornerCheck form profiles criticalQ box_001111011 :=
  cornerCheck_leaf box_001111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt33 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_split box_00111101 true check_001111010 check_001111011

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw167 := cornerPower qLo qHi (13997991/33554432:ℚ) (2501582383979,2501582384005) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (15362137/33554432:ℚ) (2898844936324,2898844936351) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (18192295/33554432:ℚ) (3789815456998,3789815457026) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (19556441/33554432:ℚ) (4250006379146,4250006379173) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw167,pw168,pw169,pw170]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt36 pt34 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw171 := cornerPower qLo qHi (6195115/16777216:ℚ) (2061737856832,2061737856857) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (8484949/16777216:ℚ) (3394213112337,3394213112365) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (9340843/16777216:ℚ) (3952668814551,3952668814579) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (9533525/16777216:ℚ) (4082676629188,4082676629215) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw54,pw35,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (26844745/67108864:ℚ) (2340511416501,2340511416527) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (36069815/67108864:ℚ) (3737981045921,3737981045948) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (35233353/67108864:ℚ) (3601524905112,3601524905140) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw175,pw176,pw177,pw176]⟩

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_leaf box_0011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt38 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def pw178 := cornerPower qLo qHi (14454515/33554432:ℚ) (2632120228171,2632120228197) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (19099917/33554432:ℚ) (4093836505554,4093836505582) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (16551667/33554432:ℚ) (3262586906637,3262586906665) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (17002765/33554432:ℚ) (3404638322331,3404638322359) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw54,pw15,![pw178,pw179,pw180,pw181]⟩

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_leaf box_0011111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt39 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw182 := cornerPower qLo qHi (30060267/67108864:ℚ) (2800177743654,2800177743681) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (32854293/67108864:ℚ) (3223769856185,3223769856213) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (34254571/67108864:ℚ) (3444242372665,3444242372693) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (37048597/67108864:ℚ) (3900019722881,3900019722909) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw54,![pw182,pw183,pw184,pw185]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt42 pt40 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def box_001111111100 : RayRectangle := box_00111111110.half true false

private def pw186 := cornerPower qLo qHi (55753775/134217728:ℚ) (2484736694458,2484736694485) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (74269649/134217728:ℚ) (3914416167903,3914416167931) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (68336687/134217728:ℚ) (3430510809463,3430510809491) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (70075345/134217728:ℚ) (3569873542972,3569873543000) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw54,pw74,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (14226253/33554432:ℚ) (2566544998626,2566544998652) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (17231027/33554432:ℚ) (3477366523192,3477366523220) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (17371981/33554432:ℚ) (3522559647946,3522559647974) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (18279603/33554432:ℚ) (3818683169993,3818683170021) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw74,pw54,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (58969297/134217728:ℚ) (2715669164569,2715669164596) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (71054127/134217728:ℚ) (3649225883922,3649225883950) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (67357905/134217728:ℚ) (3352960589300,3352960589327) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw194,pw195,pw196,pw195]⟩

private theorem check_001111111100 : CornerCheck form profiles criticalQ box_001111111100 :=
  cornerCheck_leaf box_001111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_001111111101 : RayRectangle := box_00111111110.half true true

private def pw197 := cornerPower qLo qHi (30516791/67108864:ℚ) (2867878914314,2867878914341) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (36592073/67108864:ℚ) (3824125816068,3824125816095) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (32613943/67108864:ℚ) (3186470285955,3186470285983) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (34494921/67108864:ℚ) (3482624388755,3482624388782) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw74,pw15,![pw197,pw198,pw199,pw200]⟩

private theorem check_001111111101 : CornerCheck form profiles criticalQ box_001111111101 :=
  cornerCheck_leaf box_001111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt43 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_split box_00111111110 true check_001111111100 check_001111111101

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw201 := cornerPower qLo qHi (62184819/134217728:ℚ) (2954089158115,2954089158142) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (67838605/134217728:ℚ) (3390965319686,3390965319714) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (66379123/134217728:ℚ) (3276066778489,3276066778517) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (72032909/134217728:ℚ) (3729220239805,3729220239833) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw74,![pw201,pw202,pw203,pw204]⟩

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt47 pt44 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def box_0011111111110 : RayRectangle := box_001111111111.half false false

private def box_00111111111100 : RayRectangle := box_0011111111110.half true false

private def pw205 := cornerPower qLo qHi (120002879/268435456:ℚ) (2791391126549,2791391126576) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (144238273/268435456:ℚ) (3736298130755,3736298130782) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (132585791/268435456:ℚ) (3269324278477,3269324278504) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (140043969/268435456:ℚ) (3565565998956,3565565998984) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw74,pw76,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (30288529/67108864:ℚ) (2833953714721,2833953714748) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (34723183/67108864:ℚ) (3519221184167,3519221184195) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (33434257/67108864:ℚ) (3314431384658,3314431384685) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (35771759/67108864:ℚ) (3689143038853,3689143038881) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw76,pw74,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (123218401/268435456:ℚ) (2910866243219,2910866243246) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (141022751/268435456:ℚ) (3605144108927,3605144108955) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (131607009/268435456:ℚ) (3231153915566,3231153915593) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw213,pw214,pw215,pw214]⟩

private def pw216 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw217 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap18Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw217.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw217 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111111100 : CornerCheck form profiles criticalQ box_00111111111100 :=
  cornerCheck_leaf box_00111111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_00111111111101 : RayRectangle := box_0011111111110.half true true

private def pw218 := cornerPower qLo qHi (62641343/134217728:ℚ) (2988536238180,2988536238208) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (71576385/134217728:ℚ) (3691829574488,3691829574516) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (64738495/134217728:ℚ) (3148661174473,3148661174500) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (69479233/134217728:ℚ) (3521861380376,3521861380403) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw76,pw15,![pw218,pw219,pw220,pw221]⟩

private def gap19Cap : ℚ := pw216.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_uniform pw216 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111111101 : CornerCheck form profiles criticalQ box_00111111111101 :=
  cornerCheck_leaf box_00111111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt48 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_split box_0011111111110 true check_00111111111100 check_00111111111101

private def box_0011111111111 : RayRectangle := box_001111111111.half false true

private def box_00111111111110 : RayRectangle := box_0011111111111.half true false

private def pw222 := cornerPower qLo qHi (126433923/268435456:ℚ) (3032179317867,3032179317894) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (137807229/268435456:ℚ) (3475727909156,3475727909184) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (130628227/268435456:ℚ) (3193149251603,3193149251630) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (142001533/268435456:ℚ) (3644883233126,3644883233153) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw15,pw76,![pw222,pw223,pw224,pw225]⟩

private theorem check_00111111111110 : CornerCheck form profiles criticalQ box_00111111111110 :=
  cornerCheck_leaf box_00111111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt49 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_00111111111111 : RayRectangle := box_0011111111111.half true true

private def box_001111111111110 : RayRectangle := box_00111111111111.half false false

private def pw226 := cornerPower qLo qHi (62413081/134217728:ℚ) (2971294274358,2971294274385) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (69707495/134217728:ℚ) (3540217749188,3540217749216) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (65558809/134217728:ℚ) (3212130839207,3212130839235) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (70756071/134217728:ℚ) (3624993573201,3624993573229) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw216,pw76,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (126890447/268435456:ℚ) (3049550607183,3049550607210) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (141545009/268435456:ℚ) (3626328084000,3626328084028) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (128987599/268435456:ℚ) (3129819145319,3129819145346) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (139447857/268435456:ℚ) (3541540656763,3541540656790) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw216,pw15,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw235 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (-1/64:ℚ) (-1/128:ℚ) pw235.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw235 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111111110 : CornerCheck form profiles criticalQ box_001111111111110 :=
  cornerCheck_leaf box_001111111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_001111111111111 : RayRectangle := box_00111111111111.half false true

private def pw236 := cornerPower qLo qHi (4015569/8388608:ℚ) (3111018887908,3111018887936) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (4373039/8388608:ℚ) (3561260374698,3561260374726) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw236,pw237,pw236,pw237]⟩

private def gap21Cap : ℚ := pw234.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw234 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111111111 : CornerCheck form profiles criticalQ box_001111111111111 :=
  cornerCheck_leaf box_001111111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_00111111111111 : CornerCheck form profiles criticalQ box_00111111111111 :=
  cornerCheck_split box_00111111111111 false check_001111111111110 check_001111111111111

private theorem check_0011111111111 : CornerCheck form profiles criticalQ box_0011111111111 :=
  cornerCheck_split box_0011111111111 true check_00111111111110 check_00111111111111

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_split box_001111111111 false check_0011111111110 check_0011111111111

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_split box_00111111111 true check_001111111110 check_001111111111

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_split box_0011111111 false check_00111111110 check_00111111111

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw238 := cornerPower qLo qHi (3102521/8388608:ℚ) (2066976568957,2066976568982) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (7296825/8388608:ℚ) (8017169378110,8017169378125) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (9480391/8388608:ℚ) (12140012129981,12140012130000) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw238,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (2583403/4194304:ℚ) (4638916085229,4638916085256) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (486251/4194304:ℚ) (328694961833,328694961843) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (3708053/4194304:ℚ) (8225879848886,8225879848900) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw241,pw242,pw241,pw243]⟩

private def gap22Cap : ℚ := pw13.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw244 := cornerPower qLo qHi (6318043/8388608:ℚ) (6380864313131,6380864313153) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (10459173/8388608:ℚ) (14185714321338,14185714321374) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw244,pw244,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (1047791/1048576:ℚ) (9988137024841,9988137024844) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (523503/1048576:ℚ) (3325426415833,3325426415861) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (1049361/1048576:ℚ) (10011868171364,10011868171367) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw246,pw247,pw247,pw248]⟩

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw249 := cornerPower qLo qHi (3559045/8388608:ℚ) (2569384120180,2569384120207) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (635259/8388608:ℚ) (167367294251,167367294259) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (5656197/8388608:ℚ) (5354381384971,5354381384996) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (6926715/8388608:ℚ) (7382278533780,7382278533798) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (9182375/16777216:ℚ) (3846914159771,3846914159799) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (3400537/16777216:ℚ) (796797115477,796797115494) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (11789145/16777216:ℚ) (5716420546082,5716420546107) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw253,pw254,pw253,pw255]⟩

private def gap24Cap : ℚ := pw35.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt34 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def box_01100100 : RayRectangle := box_0110010.half true false

private def pw256 := cornerPower qLo qHi (3787307/8388608:ℚ) (2835426004212,2835426004239) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (2504149/8388608:ℚ) (1471795802512,1471795802534) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (4835883/8388608:ℚ) (4176904998238,4176904998265) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (5649877/8388608:ℚ) (5344902028189,5344902028215) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (17213513/33554432:ℚ) (3471766181873,3471766181901) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (12146615/33554432:ℚ) (1997857770326,1997857770351) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (20535223/33554432:ℚ) (4592043618250,4592043618277) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw260,pw261,pw260,pw262]⟩

private def gap25Cap : ℚ := pw54.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100100 : CornerCheck form profiles criticalQ box_01100100 :=
  cornerCheck_leaf box_01100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt40 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_01100101 : RayRectangle := box_0110010.half true true

private def box_011001010 : RayRectangle := box_01100101.half false false

private def box_0110010100 : RayRectangle := box_011001010.half true false

private def pw263 := cornerPower qLo qHi (1950719/4194304:ℚ) (2972043352734,2972043352761) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (1719297/4194304:ℚ) (2432930820094,2432930820120) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (2212863/4194304:ℚ) (3629504930120,3629504930148) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (2505729/4194304:ℚ) (4419803771509,4419803771536) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw54,pw35,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (33275789/67108864:ℚ) (3289567151975,3289567152002) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (29638771/67108864:ℚ) (2738202679093,2738202679120) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (38027379/67108864:ℚ) (4064582212268,4064582212295) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw267,pw268,pw267,pw269]⟩

private def gap26Cap : ℚ := pw74.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_uniform pw74 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110010100 : CornerCheck form profiles criticalQ box_0110010100 :=
  cornerCheck_leaf box_0110010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt44 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_0110010101 : RayRectangle := box_011001010.half true true

private def box_01100101010 : RayRectangle := box_0110010101.half false false

private def box_011001010100 : RayRectangle := box_01100101010.half true false

private def pw270 := cornerPower qLo qHi (7917007/16777216:ℚ) (3041238127450,3041238127478) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (7811633/16777216:ℚ) (2977331667363,2977331667390) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (8441295/16777216:ℚ) (3366576905784,3366576905812) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (9384497/16777216:ℚ) (3981987212708,3981987212736) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw74,pw54,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (65400341/134217728:ℚ) (3199833377180,3199833377207) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (64623083/134217728:ℚ) (3139769025612,3139769025640) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (73011691/134217728:ℚ) (3809852975311,3809852975338) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw274,pw275,pw274,pw276]⟩

private def gap27Cap : ℚ := pw76.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_uniform pw76 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001010100 : CornerCheck form profiles criticalQ box_011001010100 :=
  cornerCheck_leaf box_011001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt49 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_011001010101 : RayRectangle := box_01100101010.half true true

private def box_0110010101010 : RayRectangle := box_011001010101.half false false

private def box_01100101010100 : RayRectangle := box_0110010101010.half true false

private def pw277 := cornerPower qLo qHi (15948145/33554432:ℚ) (3076055478038,3076055478065) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (16557711/33554432:ℚ) (3264475377005,3264475377033) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (16472433/33554432:ℚ) (3237867273378,3237867273405) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (18130575/33554432:ℚ) (3769457034581,3769457034609) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw76,pw74,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (129649445/268435456:ℚ) (3155310800764,3155310800791) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (134591707/268435456:ℚ) (3348066249626,3348066249653) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (142980315/268435456:ℚ) (3684782909994,3684782910021) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw281,pw282,pw281,pw283]⟩

private def gap28Cap : ℚ := pw216.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_uniform pw216 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100101010100 : CornerCheck form profiles criticalQ box_01100101010100 :=
  cornerCheck_leaf box_01100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt54 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_01100101010101 : RayRectangle := box_0110010101010.half true true

private def box_011001010101010 : RayRectangle := box_01100101010101.half false false

private def pw284 := cornerPower qLo qHi (32010421/67108864:ℚ) (3093518952643,3093518952670) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (34049867/67108864:ℚ) (3411676695417,3411676695445) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (32534709/67108864:ℚ) (3174209217194,3174209217221) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (35622731/67108864:ℚ) (3664813031148,3664813031175) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw216,pw76,![pw284,pw285,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (130105969/268435456:ℚ) (3172938714458,3172938714486) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (138329487/268435456:ℚ) (3496628508193,3496628508221) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (128008817/268435456:ℚ) (3092260468197,3092260468224) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (140426639/268435456:ℚ) (3581020475422,3581020475450) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw216,pw15,![pw288,pw289,pw290,pw291]⟩

private def gap29Cap : ℚ := pw234.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_uniform pw234 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001010101010 : CornerCheck form profiles criticalQ box_011001010101010 :=
  cornerCheck_leaf box_011001010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt57 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_011001010101011 : RayRectangle := box_01100101010101.half false true

private def pw292 := cornerPower qLo qHi (65856865/134217728:ℚ) (3235307762456,3235307762484) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (68360863/134217728:ℚ) (3432434579889,3432434579916) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (63759713/134217728:ℚ) (3073543952495,3073543952523) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (70458015/134217728:ℚ) (3600820900464,3600820900492) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw76,pw15,![pw292,pw293,pw294,pw295]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/128:ℚ) (1/64:ℚ) pw235.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw235 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001010101011 : CornerCheck form profiles criticalQ box_011001010101011 :=
  cornerCheck_leaf box_011001010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt73 pt71 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_01100101010101 : CornerCheck form profiles criticalQ box_01100101010101 :=
  cornerCheck_split box_01100101010101 false check_011001010101010 check_011001010101011

private theorem check_0110010101010 : CornerCheck form profiles criticalQ box_0110010101010 :=
  cornerCheck_split box_0110010101010 true check_01100101010100 check_01100101010101

private def box_0110010101011 : RayRectangle := box_011001010101.half false true

private def box_01100101010110 : RayRectangle := box_0110010101011.half true false

private def pw296 := cornerPower qLo qHi (132864967/268435456:ℚ) (3280241833524,3280241833551) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (131376185/268435456:ℚ) (3222176409944,3222176409971) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (128670663/268435456:ℚ) (3117639082707,3117639082734) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (143959097/268435456:ℚ) (3724842682451,3724842682479) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw74,pw76,![pw296,pw297,pw298,pw299]⟩

private def gap31Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw217.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw217 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100101010110 : CornerCheck form profiles criticalQ box_01100101010110 :=
  cornerCheck_leaf box_01100101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt71 pt69 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_01100101010111 : RayRectangle := box_0110010101011.half true true

private def pw300 := cornerPower qLo qHi (33732313/67108864:ℚ) (3361384425591,3361384425618) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (33376551/67108864:ℚ) (3305369094246,3305369094274) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (31635161/67108864:ℚ) (3036236900170,3036236900197) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (35473703/67108864:ℚ) (3640542491059,3640542491086) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw74,pw15,![pw300,pw301,pw302,pw303]⟩

private theorem check_01100101010111 : CornerCheck form profiles criticalQ box_01100101010111 :=
  cornerCheck_leaf box_01100101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_0110010101011 : CornerCheck form profiles criticalQ box_0110010101011 :=
  cornerCheck_split box_0110010101011 true check_01100101010110 check_01100101010111

private theorem check_011001010101 : CornerCheck form profiles criticalQ box_011001010101 :=
  cornerCheck_split box_011001010101 false check_0110010101010 check_0110010101011

private theorem check_01100101010 : CornerCheck form profiles criticalQ box_01100101010 :=
  cornerCheck_split box_01100101010 true check_011001010100 check_011001010101

private def box_01100101011 : RayRectangle := box_0110010101.half false true

private def box_011001010110 : RayRectangle := box_01100101011.half true false

private def pw304 := cornerPower qLo qHi (68615863/134217728:ℚ) (3452750066222,3452750066250) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (61407561/134217728:ℚ) (2895780901190,2895780901217) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (64421559/134217728:ℚ) (3124264469873,3124264469900) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (73990473/134217728:ℚ) (3891120524366,3891120524394) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw54,pw74,![pw304,pw305,pw306,pw307]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw101.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001010110 : CornerCheck form profiles criticalQ box_011001010110 :=
  cornerCheck_leaf box_011001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt69 pt67 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_011001010111 : RayRectangle := box_01100101011.half true true

private def pw308 := cornerPower qLo qHi (17670037/33554432:ℚ) (3618830468534,3618830468562) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (15884395/33554432:ℚ) (3056589562371,3056589562399) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (15572885/33554432:ℚ) (2962128601681,2962128601709) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (17981547/33554432:ℚ) (3720467023011,3720467023039) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw54,pw15,![pw308,pw309,pw310,pw311]⟩

private theorem check_011001010111 : CornerCheck form profiles criticalQ box_011001010111 :=
  cornerCheck_leaf box_011001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_01100101011 : CornerCheck form profiles criticalQ box_01100101011 :=
  cornerCheck_split box_01100101011 true check_011001010110 check_011001010111

private theorem check_0110010101 : CornerCheck form profiles criticalQ box_0110010101 :=
  cornerCheck_split box_0110010101 false check_01100101010 check_01100101011

private theorem check_011001010 : CornerCheck form profiles criticalQ box_011001010 :=
  cornerCheck_split box_011001010 true check_0110010100 check_0110010101

private def box_011001011 : RayRectangle := box_01100101.half false true

private def box_0110010110 : RayRectangle := box_011001011.half true false

private def pw312 := cornerPower qLo qHi (36491311/67108864:ℚ) (3807449086845,3807449086872) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (26423249/67108864:ℚ) (2282533775572,2282533775597) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (32297007/67108864:ℚ) (3137530809769,3137530809796) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (39006161/67108864:ℚ) (4231641343097,4231641343124) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw35,pw54,![pw312,pw313,pw314,pw315]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw85.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw85 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110010110 : CornerCheck form profiles criticalQ box_0110010110 :=
  cornerCheck_leaf box_0110010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt67 pt65 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_0110010111 : RayRectangle := box_011001011.half true true

private def pw316 := cornerPower qLo qHi (9638899/16777216:ℚ) (4154430200065,4154430200092) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (7138317/16777216:ℚ) (2580965936900,2580965936926) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (7541747/16777216:ℚ) (2815950665438,2815950665465) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (9235469/16777216:ℚ) (3882228831182,3882228831210) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw316,pw317,pw318,pw319]⟩

private theorem check_0110010111 : CornerCheck form profiles criticalQ box_0110010111 :=
  cornerCheck_leaf box_0110010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_011001011 : CornerCheck form profiles criticalQ box_011001011 :=
  cornerCheck_split box_011001011 true check_0110010110 check_0110010111

private theorem check_01100101 : CornerCheck form profiles criticalQ box_01100101 :=
  cornerCheck_split box_01100101 false check_011001010 check_011001011

private theorem check_0110010 : CornerCheck form profiles criticalQ box_0110010 :=
  cornerCheck_split box_0110010 true check_01100100 check_01100101

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw320 := cornerPower qLo qHi (20429035/33554432:ℚ) (4554464792344,4554464792371) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (8931093/33554432:ℚ) (1227133430588,1227133430608) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (16234731/33554432:ℚ) (3164125671365,3164125671392) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (21514005/33554432:ℚ) (4943754152487,4943754152513) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw320,pw321,pw322,pw323]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100110 : CornerCheck form profiles criticalQ box_01100110 :=
  cornerCheck_leaf box_01100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt65 pt63 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def pw324 := cornerPower qLo qHi (2811665/4194304:ℚ) (5305151989440,5305151989465) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (1382639/4194304:ℚ) (1722366526286,1722366526309) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (1763089/4194304:ℚ) (2531878315409,2531878315436) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (2431215/4194304:ℚ) (4213305676063,4213305676090) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw324,pw325,pw326,pw327]⟩

private theorem check_01100111 : CornerCheck form profiles criticalQ box_01100111 :=
  cornerCheck_leaf box_01100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_0110011 : CornerCheck form profiles criticalQ box_0110011 :=
  cornerCheck_split box_0110011 true check_01100110 check_01100111

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def pw328 := cornerPower qLo qHi (12397897/16777216:ℚ) (6191280911079,6191280911102) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (185015/16777216:ℚ) (7896149642,7896149645) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (8203593/16777216:ℚ) (3217563482666,3217563482694) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (12767927/16777216:ℚ) (6486706259270,6486706259292) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw328,pw329,pw330,pw331]⟩

private def gap35Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw37.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw37 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_leaf box_011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt63 pt59 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half true false

private def pw332 := cornerPower qLo qHi (26860079/33554432:ℚ) (7027892237908,7027892237928) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (2500049/33554432:ℚ) (163108697224,163108697231) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (14277167/33554432:ℚ) (2581118660935,2581118660961) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (23471569/33554432:ℚ) (5675465721929,5675465721954) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw332,pw333,pw334,pw335]⟩

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt81 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half true true

private def pw336 := cornerPower qLo qHi (7231091/8388608:ℚ) (7903000182968,7903000182984) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (1157517/8388608:ℚ) (433186244770,433186244782) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (3036787/8388608:ℚ) (1997996721134,1997996721159) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (5351821/8388608:ℚ) (4904941485640,4904941485667) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw336,pw337,pw338,pw339]⟩

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_leaf box_0110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt82 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 true check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw340 := cornerPower qLo qHi (18828941/16777216:ℚ) (12006491809162,12006491809180) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (6246029/16777216:ℚ) (2088658273427,2088658273452) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (14725491/16777216:ℚ) (8132268289514,8132268289528) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw340,pw341,pw341,pw342]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt83 pt61 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw343 := cornerPower qLo qHi (10446613/8388608:ℚ) (14158723885034,14158723885070) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (2058005/8388608:ℚ) (1078417622968,1078417622987) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (6330603/8388608:ℚ) (6400981068594,6400981068617) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw343,pw344,pw344,pw345]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half false false

private def box_1000000 : RayRectangle := box_100000.half true false

private def box_10000000 : RayRectangle := box_1000000.half true false

private def box_100000000 : RayRectangle := box_10000000.half false false

private def box_1000000000 : RayRectangle := box_100000000.half true false

private def pw346 := cornerPower qLo qHi (36583315/134217728:ℚ) (1274225082026,1274225082046) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (174995347/134217728:ℚ) (15226988492271,15226988492317) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (93440109/134217728:ℚ) (5632777175095,5632777175120) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw74,![pw346,pw347,pw348,pw346]⟩

private def pw349 := cornerPower qLo qHi (23721227/134217728:ℚ) (641271504732,641271504747) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (162133259/134217728:ℚ) (13491665231010,13491665231040) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (89524981/134217728:ℚ) (5263317233682,5263317233708) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (40498443/134217728:ℚ) (1497030321812,1497030321834) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw45,pw74,![pw349,pw350,pw351,pw352]⟩

private theorem check_1000000000 : CornerCheck form profiles criticalQ box_1000000000 :=
  cornerCheck_leaf box_1000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt88 pt26 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1000000001 : RayRectangle := box_100000000.half true true

private def pw353 := cornerPower qLo qHi (17259515/67108864:ℚ) (1162161021932,1162161021952) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (88562683/67108864:ℚ) (15521790722421,15521790722470) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (45655045/67108864:ℚ) (5430625576169,5430625576194) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw54,![pw353,pw354,pw355,pw353]⟩

private def pw356 := cornerPower qLo qHi (10828471/67108864:ℚ) (555101626001,555101626015) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (82131639/67108864:ℚ) (13773671307938,13773671307970) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (43697481/67108864:ℚ) (5066222544519,5066222544545) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (19217079/67108864:ℚ) (1377903281529,1377903281551) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw45,pw54,![pw356,pw357,pw358,pw359]⟩

private theorem check_1000000001 : CornerCheck form profiles criticalQ box_1000000001 :=
  cornerCheck_leaf box_1000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt90 pt89 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_100000000 : CornerCheck form profiles criticalQ box_100000000 :=
  cornerCheck_split box_100000000 true check_1000000000 check_1000000001

private def box_100000001 : RayRectangle := box_10000000.half false true

private def pw360 := cornerPower qLo qHi (4397427/67108864:ℚ) (133066307099,133066307105) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (75700595/67108864:ℚ) (12103871272016,12103871272035) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (41739917/67108864:ℚ) (4711246938023,4711246938050) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (21174643/67108864:ℚ) (1606908611396,1606908611419) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw26,pw54,![pw360,pw361,pw362,pw363]⟩

private theorem check_100000001 : CornerCheck form profiles criticalQ box_100000001 :=
  cornerCheck_leaf box_100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt91 pt27 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_10000000 : CornerCheck form profiles criticalQ box_10000000 :=
  cornerCheck_split box_10000000 false check_100000000 check_100000001

private def box_10000001 : RayRectangle := box_1000000.half true true

private def pw364 := cornerPower qLo qHi (7597615/33554432:ℚ) (949694896569,949694896587) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (45346351/33554432:ℚ) (16117628246214,16117628246269) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (21762513/33554432:ℚ) (5034569114753,5034569114780) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw364,pw365,pw366,pw364]⟩

private def pw367 := cornerPower qLo qHi (1166571/33554432:ℚ) (48729879920,48729879925) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (38915307/33554432:ℚ) (12648089745795,12648089745818) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (19804949/33554432:ℚ) (4335921069278,4335921069305) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (9555179/33554432:ℚ) (1365794687914,1365794687935) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw26,pw35,![pw367,pw368,pw369,pw370]⟩

private theorem check_10000001 : CornerCheck form profiles criticalQ box_10000001 :=
  cornerCheck_leaf box_10000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt93 pt92 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1000000 : CornerCheck form profiles criticalQ box_1000000 :=
  cornerCheck_split box_1000000 true check_10000000 check_10000001

private def box_1000001 : RayRectangle := box_100000.half true true

private def pw371 := cornerPower qLo qHi (2766665/16777216:ℚ) (574578658501,574578658515) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (23738185/16777216:ℚ) (17333953065876,17333953065943) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (9816247/16777216:ℚ) (4276232166466,4276232166493) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw371,pw372,pw373,pw371]⟩

private def pw374 := cornerPower qLo qHi (448857/16777216:ℚ) (32171337788,32171337792) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (20522663/16777216:ℚ) (13762778472317,13762778472349) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (8837465/16777216:ℚ) (3620418869556,3620418869583) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (3745447/16777216:ℚ) (928638489004,928638489022) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw374,pw375,pw376,pw377]⟩

private theorem check_1000001 : CornerCheck form profiles criticalQ box_1000001 :=
  cornerCheck_leaf box_1000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt95 pt94 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_100000 : CornerCheck form profiles criticalQ box_100000 :=
  cornerCheck_split box_100000 true check_1000000 check_1000001

private def box_100001 : RayRectangle := box_10000.half false true

private def pw378 := cornerPower qLo qHi (3664379/16777216:ℚ) (896983290048,896983290066) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (17307141/16777216:ℚ) (10505231070721,10505231070728) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (7858683/16777216:ℚ) (3005804309169,3005804309196) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (4724229/16777216:ℚ) (1341696064785,1341696064806) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw378,pw379,pw380,pw381]⟩

private theorem check_100001 : CornerCheck form profiles criticalQ box_100001 :=
  cornerCheck_leaf box_100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt96 pt28 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_split box_10000 false check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw382 := cornerPower qLo qHi (175595/4194304:ℚ) (65416526653,65416526658) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (6467051/4194304:ℚ) (19863074096668,19863074096763) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (1921557/4194304:ℚ) (2901931784447,2901931784474) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw382,pw383,pw384,pw382]⟩

private def pw385 := cornerPower qLo qHi (716083/2097152:ℚ) (1821172254656,1821172254680) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (2429645/2097152:ℚ) (12626982295483,12626982295506) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (332493/2097152:ℚ) (539848452553,539848452566) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw385,pw386,pw385,pw387]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt98 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw388 := cornerPower qLo qHi (5264473/33554432:ℚ) (530962814532,530962814545) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (32484263/33554432:ℚ) (9499236125109,9499236125115) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (17847385/33554432:ℚ) (3676566552661,3676566552689) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (11512743/33554432:ℚ) (1835152909985,1835152910008) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower qLo qHi (11695517/33554432:ℚ) (1881543980537,1881543980561) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (26053219/33554432:ℚ) (6696237456977,6696237456998) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (15889821/33554432:ℚ) (3058244602828,3058244602856) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (13470307/33554432:ℚ) (2353773197105,2353773197131) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw392,pw393,pw394,pw395]⟩

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_leaf box_1001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt100 pt33 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw396 := cornerPower qLo qHi (6879901/16777216:ℚ) (2434452200268,2434452200295) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (14091619/16777216:ℚ) (7584462710839,7584462710856) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (5703011/16777216:ℚ) (1808263471925,1808263471948) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw396,pw397,pw396,pw398]⟩

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt97 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def pw399 := cornerPower qLo qHi (4472093/8388608:ℚ) (3689957906459,3689957906487) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (8110819/8388608:ℚ) (9480246322095,9480246322101) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (2374941/8388608:ℚ) (1353261688021,1353261688042) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (1819363/8388608:ℚ) (887050983830,887050983848) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw399,pw400,pw401,pw402]⟩

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_leaf box_100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt99 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def box_10011000 : RayRectangle := box_1001100.half true false

private def box_100110000 : RayRectangle := box_10011000.half true false

private def pw403 := cornerPower qLo qHi (21326749/67108864:ℚ) (1625242349194,1625242349217) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (49976419/67108864:ℚ) (6267602088925,6267602088947) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (33909661/67108864:ℚ) (3389437739828,3389437739856) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (29004899/67108864:ℚ) (2645968329488,2645968329515) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw13,pw54,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (27757793/67108864:ℚ) (2467933050739,2467933050765) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (43545375/67108864:ℚ) (5038300281943,5038300281969) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (31952097/67108864:ℚ) (3084590090291,3084590090318) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (30962463/67108864:ℚ) (2934544805471,2934544805498) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw35,pw54,![pw407,pw408,pw409,pw410]⟩

private theorem check_100110000 : CornerCheck form profiles criticalQ box_100110000 :=
  cornerCheck_leaf box_100110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt104 pt39 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_100110001 : RayRectangle := box_10011000.half true true

private def pw411 := cornerPower qLo qHi (14911039/33554432:ℚ) (2765092484628,2765092484655) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (22837697/33554432:ℚ) (5434462469779,5434462469805) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (14449089/33554432:ℚ) (2630554366866,2630554366893) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw411,pw412,pw411,pw413]⟩

private theorem check_100110001 : CornerCheck form profiles criticalQ box_100110001 :=
  cornerCheck_leaf box_100110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt101 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_10011000 : CornerCheck form profiles criticalQ box_10011000 :=
  cornerCheck_split box_10011000 true check_100110000 check_100110001

private def box_10011001 : RayRectangle := box_1001100.half true true

private def pw414 := cornerPower qLo qHi (4243831/8388608:ℚ) (3395933392839,3395933392866) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (6241929/8388608:ℚ) (6259456974185,6259456974208) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (3195255/8388608:ℚ) (2165750789128,2165750789154) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (3096201/8388608:ℚ) (2060306996564,2060306996589) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw414,pw415,pw416,pw417]⟩

private theorem check_10011001 : CornerCheck form profiles criticalQ box_10011001 :=
  cornerCheck_leaf box_10011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_1001100 : CornerCheck form profiles criticalQ box_1001100 :=
  cornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def box_100110100 : RayRectangle := box_10011010.half false false

private def box_1001101000 : RayRectangle := box_100110100.half true false

private def box_10011010000 : RayRectangle := box_1001101000.half true false

private def pw418 := cornerPower qLo qHi (53451301/134217728:ℚ) (2324075348172,2324075348198) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (84960731/134217728:ℚ) (4844396633515,4844396633541) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (66034213/134217728:ℚ) (3249127558566,3249127558593) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (63989211/134217728:ℚ) (3091096805371,3091096805398) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw35,pw74,![pw418,pw419,pw420,pw421]⟩

private def pw422 := cornerPower qLo qHi (59882345/134217728:ℚ) (2782614705399,2782614705426) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (78529687/134217728:ℚ) (4276207223840,4276207223867) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (64076649/134217728:ℚ) (3097794086983,3097794087010) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (65946775/134217728:ℚ) (3242311258451,3242311258478) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw54,pw74,![pw422,pw423,pw424,pw425]⟩

private theorem check_10011010000 : CornerCheck form profiles criticalQ box_10011010000 :=
  cornerCheck_leaf box_10011010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt108 pt43 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_10011010001 : RayRectangle := box_1001101000.half true true

private def pw426 := cornerPower qLo qHi (30973315/67108864:ℚ) (2936175146795,2936175146822) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (40329853/67108864:ℚ) (4461494835961,4461494835988) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (31941245/67108864:ℚ) (3082929801162,3082929801189) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw426,pw427,pw426,pw428]⟩

private theorem check_10011010001 : CornerCheck form profiles criticalQ box_10011010001 :=
  cornerCheck_leaf box_10011010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt105 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1001101000 : CornerCheck form profiles criticalQ box_1001101000 :=
  cornerCheck_split box_1001101000 true check_10011010000 check_10011010001

private def box_1001101001 : RayRectangle := box_100110100.half true true

private def box_10011010010 : RayRectangle := box_1001101001.half true false

private def pw429 := cornerPower qLo qHi (57579871/134217728:ℚ) (2614954627795,2614954627821) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (89220769/134217728:ℚ) (5234998189479,5234998189505) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (61774175/134217728:ℚ) (2923230054483,2923230054510) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (59860641/134217728:ℚ) (2781016373358,2781016373385) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw35,pw61,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (64010915/134217728:ℚ) (3092758716144,3092758716172) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (82789725/134217728:ℚ) (4649667116652,4649667116679) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (59816611/134217728:ℚ) (2777774945133,2777774945159) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (61818205/134217728:ℚ) (2926533097549,2926533097577) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw54,pw61,![pw433,pw434,pw435,pw436]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw85.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw85 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011010010 : CornerCheck form profiles criticalQ box_10011010010 :=
  cornerCheck_leaf box_10011010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt111 pt110 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_10011010011 : RayRectangle := box_1001101001.half true true

private def pw437 := cornerPower qLo qHi (1032425/2097152:ℚ) (3252324551727,3252324551754) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (1326871/2097152:ℚ) (4840693023163,4840693023189) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (901353/2097152:ℚ) (2622640579541,2622640579568) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (933655/2097152:ℚ) (2773162127608,2773162127635) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw54,pw35,![pw437,pw438,pw439,pw440]⟩

private def gap37Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw77.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw77 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011010011 : CornerCheck form profiles criticalQ box_10011010011 :=
  cornerCheck_leaf box_10011010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt106 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1001101001 : CornerCheck form profiles criticalQ box_1001101001 :=
  cornerCheck_split box_1001101001 true check_10011010010 check_10011010011

private theorem check_100110100 : CornerCheck form profiles criticalQ box_100110100 :=
  cornerCheck_split box_100110100 true check_1001101000 check_1001101001

private def box_100110101 : RayRectangle := box_10011010.half false true

private def box_1001101010 : RayRectangle := box_100110101.half true false

private def box_10011010100 : RayRectangle := box_1001101010.half false false

private def box_100110101000 : RayRectangle := box_10011010100.half true false

private def pw441 := cornerPower qLo qHi (63097867/134217728:ℚ) (3023130485701,3023130485728) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (75314165/134217728:ℚ) (4002029265495,4002029265522) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (66925557/134217728:ℚ) (3318913851051,3318913851078) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw441,pw442,pw441,pw443]⟩

private theorem check_100110101000 : CornerCheck form profiles criticalQ box_100110101000 :=
  cornerCheck_leaf box_100110101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt109 pt48 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_100110101001 : RayRectangle := box_10011010100.half true true

private def box_1001101010010 : RayRectangle := box_100110101001.half true false

private def pw444 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (121828975/268435456:ℚ) (2859014405997,2859014406024) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (159189393/268435456:ℚ) (4368488460856,4368488460883) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (126023279/268435456:ℚ) (3016585128571,3016585128598) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (129829265/268435456:ℚ) (3162249923587,3162249923614) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw54,pw444,![pw445,pw446,pw447,pw448]⟩

private def pw449 := cornerPower qLo qHi (128260019/268435456:ℚ) (3101883842920,3101883842947) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (152758349/268435456:ℚ) (4092096141618,4092096141645) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (124065715/268435456:ℚ) (2942655606298,2942655606325) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (131786829/268435456:ℚ) (3238154093850,3238154093878) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw74,pw444,![pw449,pw450,pw451,pw452]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (3/64:ℚ) pw101.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001101010010 : CornerCheck form profiles criticalQ box_1001101010010 :=
  cornerCheck_leaf box_1001101010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt115 pt114 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1001101010011 : RayRectangle := box_100110101001.half true true

private def pw453 := cornerPower qLo qHi (8145269/16777216:ℚ) (3181382163250,3181382163278) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (9680523/16777216:ℚ) (4182900673983,4182900674011) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (7620981/16777216:ℚ) (2862984912157,2862984912184) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (8107659/16777216:ℚ) (3158130959255,3158130959282) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw74,pw54,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (3/64:ℚ) (1/16:ℚ) pw457.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw457 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001101010011 : CornerCheck form profiles criticalQ box_1001101010011 :=
  cornerCheck_leaf box_1001101010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt110 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_100110101001 : CornerCheck form profiles criticalQ box_100110101001 :=
  cornerCheck_split box_100110101001 true check_1001101010010 check_1001101010011

private theorem check_10011010100 : CornerCheck form profiles criticalQ box_10011010100 :=
  cornerCheck_split box_10011010100 true check_100110101000 check_100110101001

private def box_10011010101 : RayRectangle := box_1001101010.half false true

private def box_100110101010 : RayRectangle := box_10011010101.half true false

private def box_1001101010100 : RayRectangle := box_100110101010.half false false

private def box_10011010101000 : RayRectangle := box_1001101010100.half true false

private def pw458 := cornerPower qLo qHi (124131449/268435456:ℚ) (2945127125547,2945127125575) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (148498311/268435456:ℚ) (3912704357348,3912704357375) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (128325753/268435456:ℚ) (3104403888368,3104403888396) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (135915399/268435456:ℚ) (3400405494162,3400405494189) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw74,pw76,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (127346971/268435456:ℚ) (3066958494090,3066958494118) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (145282789/268435456:ℚ) (3779272850885,3779272850913) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (136894181/268435456:ℚ) (3439299250166,3439299250194) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw462,pw463,pw462,pw464]⟩

private theorem check_10011010101000 : CornerCheck form profiles criticalQ box_10011010101000 :=
  cornerCheck_leaf box_10011010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt118 pt53 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_10011010101001 : RayRectangle := box_1001101010100.half true true

private def pw465 := cornerPower qLo qHi (16176407/33554432:ℚ) (3146127925420,3146127925448) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (18426601/33554432:ℚ) (3867469306716,3867469306744) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (15652119/33554432:ℚ) (2986051332749,2986051332776) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (16853737/33554432:ℚ) (3357462208685,3357462208713) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw76,pw74,![pw465,pw466,pw467,pw468]⟩

private theorem check_10011010101001 : CornerCheck form profiles criticalQ box_10011010101001 :=
  cornerCheck_leaf box_10011010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt114 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1001101010100 : CornerCheck form profiles criticalQ box_1001101010100 :=
  cornerCheck_split box_1001101010100 true check_10011010101000 check_10011010101001

private def box_1001101010101 : RayRectangle := box_100110101010.half false true

private def box_10011010101010 : RayRectangle := box_1001101010101.half true false

private def box_100110101010100 : RayRectangle := box_10011010101010.half false false

private def pw469 := cornerPower qLo qHi (32238683/67108864:ℚ) (3128555230017,3128555230045) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (35918757/67108864:ℚ) (3713199790562,3713199790590) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (31714395/67108864:ℚ) (3048298754945,3048298754972) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (34345893/67108864:ℚ) (3458807287929,3458807287957) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw216,pw76,![pw469,pw470,pw471,pw472]⟩

private theorem check_100110101010100 : CornerCheck form profiles criticalQ box_100110101010100 :=
  cornerCheck_leaf box_100110101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt119 pt56 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_100110101010101 : RayRectangle := box_10011010101010.half false true

private def pw473 := cornerPower qLo qHi (130562493/268435456:ℚ) (3190602847594,3190602847622) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (142067267/268435456:ℚ) (3647557830608,3647557830636) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (126368189/268435456:ℚ) (3029681077223,3029681077250) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (137872963/268435456:ℚ) (3478356018345,3478356018373) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw15,pw76,![pw473,pw474,pw475,pw476]⟩

private theorem check_100110101010101 : CornerCheck form profiles criticalQ box_100110101010101 :=
  cornerCheck_leaf box_100110101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt121 pt57 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_10011010101010 : CornerCheck form profiles criticalQ box_10011010101010 :=
  cornerCheck_split box_10011010101010 false check_100110101010100 check_100110101010101

private def box_10011010101011 : RayRectangle := box_1001101010101.half true true

private def pw477 := cornerPower qLo qHi (66313389/134217728:ℚ) (3270926289141,3270926289169) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (72098643/134217728:ℚ) (3734615495306,3734615495334) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (62119085/134217728:ℚ) (2949141337304,2949141337331) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (67904339/134217728:ℚ) (3396174609741,3396174609769) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw15,pw74,![pw477,pw478,pw479,pw480]⟩

private theorem check_10011010101011 : CornerCheck form profiles criticalQ box_10011010101011 :=
  cornerCheck_leaf box_10011010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt120 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1001101010101 : CornerCheck form profiles criticalQ box_1001101010101 :=
  cornerCheck_split box_1001101010101 true check_10011010101010 check_10011010101011

private theorem check_100110101010 : CornerCheck form profiles criticalQ box_100110101010 :=
  cornerCheck_split box_100110101010 false check_1001101010100 check_1001101010101

private def box_100110101011 : RayRectangle := box_10011010101.half true true

private def box_1001101010110 : RayRectangle := box_100110101011.half false false

private def pw481 := cornerPower qLo qHi (66769913/134217728:ℚ) (3306688544548,3306688544575) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (75836423/134217728:ℚ) (4046103703319,4046103703347) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (60478457/134217728:ℚ) (2826646059719,2826646059746) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (65350663/134217728:ℚ) (3195981841382,3195981841409) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw76,pw54,![pw481,pw482,pw483,pw484]⟩

private theorem check_1001101010110 : CornerCheck form profiles criticalQ box_1001101010110 :=
  cornerCheck_leaf box_1001101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt117 pt120 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1001101010111 : RayRectangle := box_100110101011.half false true

private def box_10011010101110 : RayRectangle := box_1001101010111.half true false

private def pw485 := cornerPower qLo qHi (131475541/268435456:ℚ) (3226039561985,3226039562013) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (149542827/268435456:ℚ) (3956414405685,3956414405713) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (123086933/268435456:ℚ) (2905945279532,2905945279560) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (132765611/268435456:ℚ) (3276354843180,3276354843208) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw76,pw444,![pw485,pw486,pw487,pw488]⟩

private def pw489 := cornerPower qLo qHi (134691063/268435456:ℚ) (3351984413365,3351984413393) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (146327305/268435456:ℚ) (3822428687601,3822428687629) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (122108151/268435456:ℚ) (2869405319126,2869405319153) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (133744393/268435456:ℚ) (3314720689767,3314720689794) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw15,pw444,![pw489,pw490,pw491,pw492]⟩

private theorem check_10011010101110 : CornerCheck form profiles criticalQ box_10011010101110 :=
  cornerCheck_leaf box_10011010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt125 pt123 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_10011010101111 : RayRectangle := box_1001101010111.half true true

private def pw493 := cornerPower qLo qHi (34188837/67108864:ℚ) (3433772525645,3433772525672) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (37114331/67108864:ℚ) (3910992823151,3910992823179) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (29994533/67108864:ℚ) (2790478812460,2790478812487) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (32920027/67108864:ℚ) (3233998898044,3233998898072) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw15,pw54,![pw493,pw494,pw495,pw496]⟩

private theorem check_10011010101111 : CornerCheck form profiles criticalQ box_10011010101111 :=
  cornerCheck_leaf box_10011010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt124 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1001101010111 : CornerCheck form profiles criticalQ box_1001101010111 :=
  cornerCheck_split box_1001101010111 true check_10011010101110 check_10011010101111

private theorem check_100110101011 : CornerCheck form profiles criticalQ box_100110101011 :=
  cornerCheck_split box_100110101011 false check_1001101010110 check_1001101010111

private theorem check_10011010101 : CornerCheck form profiles criticalQ box_10011010101 :=
  cornerCheck_split box_10011010101 true check_100110101010 check_100110101011

private theorem check_1001101010 : CornerCheck form profiles criticalQ box_1001101010 :=
  cornerCheck_split box_1001101010 false check_10011010100 check_10011010101

private def box_1001101011 : RayRectangle := box_100110101.half true true

private def box_10011010110 : RayRectangle := box_1001101011.half false false

private def box_100110101100 : RayRectangle := box_10011010110.half true false

private def pw497 := cornerPower qLo qHi (67226437/134217728:ℚ) (3342594119990,3342594120018) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (79574203/134217728:ℚ) (4366705878999,4366705879026) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (58837829/134217728:ℚ) (2706079429938,2706079429965) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (62796987/134217728:ℚ) (3000314039674,3000314039701) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw74,pw61,![pw497,pw498,pw499,pw500]⟩

private theorem check_100110101100 : CornerCheck form profiles criticalQ box_100110101100 :=
  cornerCheck_leaf box_100110101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt112 pt117 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_100110101101 : RayRectangle := box_10011010110.half true true

private def pw501 := cornerPower qLo qHi (34645361/67108864:ℚ) (3506728276038,3506728276065) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (40852111/67108864:ℚ) (4553412022706,4553412022733) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (28353905/67108864:ℚ) (2552462230043,2552462230069) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (30366351/67108864:ℚ) (2845503185364,2845503185391) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw74,pw35,![pw501,pw502,pw503,pw504]⟩

private theorem check_100110101101 : CornerCheck form profiles criticalQ box_100110101101 :=
  cornerCheck_leaf box_100110101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt113 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_10011010110 : CornerCheck form profiles criticalQ box_10011010110 :=
  cornerCheck_split box_10011010110 true check_100110101100 check_100110101101

private def box_10011010111 : RayRectangle := box_1001101011.half false true

private def box_100110101110 : RayRectangle := box_10011010111.half true false

private def box_1001101011100 : RayRectangle := box_100110101110.half false false

private def pw505 := cornerPower qLo qHi (34417099/67108864:ℚ) (3470179640710,3470179640738) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (38983221/67108864:ℚ) (4227697557184,4227697557212) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (29174219/67108864:ℚ) (2670491737304,2670491737331) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (31643189/67108864:ℚ) (3037458205331,3037458205358) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw76,pw61,![pw505,pw506,pw507,pw508]⟩

private theorem check_1001101011100 : CornerCheck form profiles criticalQ box_1001101011100 :=
  cornerCheck_leaf box_1001101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt128 pt124 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1001101011101 : RayRectangle := box_100110101110.half false true

private def box_10011010111010 : RayRectangle := box_1001101011101.half false false

private def pw509 := cornerPower qLo qHi (135147587/268435456:ℚ) (3370009440802,3370009440829) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (150065085/268435456:ℚ) (3978336571137,3978336571165) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (120467523/268435456:ℚ) (2808540949369,2808540949396) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (131190717/268435456:ℚ) (3214969630134,3214969630161) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw216,pw54,![pw509,pw510,pw511,pw512]⟩

private def pw513 := cornerPower qLo qHi (139276157/268435456:ℚ) (3534631688181,3534631688209) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (154325123/268435456:ℚ) (4158817557157,4158817557184) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (116207485/268435456:ℚ) (2652763169776,2652763169803) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (127062147/268435456:ℚ) (3056093473056,3056093473083) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw216,pw61,![pw513,pw514,pw515,pw516]⟩

private theorem check_10011010111010 : CornerCheck form profiles criticalQ box_10011010111010 :=
  cornerCheck_leaf box_10011010111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt130 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_10011010111011 : RayRectangle := box_1001101011101.half false true

private def pw517 := cornerPower qLo qHi (70441959/134217728:ℚ) (3599520435908,3599520435936) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (76358681/134217728:ℚ) (4090356050815,4090356050842) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (57859047/134217728:ℚ) (2635078222646,2635078222673) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (63775769/134217728:ℚ) (3074770774085,3074770774113) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw15,pw61,![pw517,pw518,pw519,pw520]⟩

private theorem check_10011010111011 : CornerCheck form profiles criticalQ box_10011010111011 :=
  cornerCheck_leaf box_10011010111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt132 pt127 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_1001101011101 : CornerCheck form profiles criticalQ box_1001101011101 :=
  cornerCheck_split box_1001101011101 false check_10011010111010 check_10011010111011

private theorem check_100110101110 : CornerCheck form profiles criticalQ box_100110101110 :=
  cornerCheck_split box_100110101110 false check_1001101011100 check_1001101011101

private def box_100110101111 : RayRectangle := box_10011010111.half true true

private def pw521 := cornerPower qLo qHi (18126561/33554432:ℚ) (3768134413454,3768134413482) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (19622175/33554432:ℚ) (4272670316415,4272670316443) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (13932257/33554432:ℚ) (2482988896380,2482988896406) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (15427871/33554432:ℚ) (2918529476256,2918529476283) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw521,pw522,pw523,pw524]⟩

private theorem check_100110101111 : CornerCheck form profiles criticalQ box_100110101111 :=
  cornerCheck_leaf box_100110101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt129 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_10011010111 : CornerCheck form profiles criticalQ box_10011010111 :=
  cornerCheck_split box_10011010111 true check_100110101110 check_100110101111

private theorem check_1001101011 : CornerCheck form profiles criticalQ box_1001101011 :=
  cornerCheck_split box_1001101011 false check_10011010110 check_10011010111

private theorem check_100110101 : CornerCheck form profiles criticalQ box_100110101 :=
  cornerCheck_split box_100110101 true check_1001101010 check_1001101011

private theorem check_10011010 : CornerCheck form profiles criticalQ box_10011010 :=
  cornerCheck_split box_10011010 false check_100110100 check_100110101

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def pw525 := cornerPower qLo qHi (18583085/33554432:ℚ) (3919654427393,3919654427420) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (23359955/33554432:ℚ) (5632749562599,5632749562623) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (12291629/33554432:ℚ) (2035793599285,2035793599310) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (12874195/33554432:ℚ) (2190828359375,2190828359400) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw54,pw13,![pw525,pw526,pw527,pw528]⟩

private theorem check_100110110 : CornerCheck form profiles criticalQ box_100110110 :=
  cornerCheck_leaf box_100110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt107 pt113 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def box_10011011100 : RayRectangle := box_1001101110.half false false

private def pw529 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (35101885/67108864:ℚ) (3580248560127,3580248560155) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (44589891/67108864:ℚ) (5231187028122,5231187028147) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (26713277/67108864:ℚ) (2322370150793,2322370150819) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (27812675/67108864:ℚ) (2475671400723,2475671400749) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw54,pw529,![pw530,pw531,pw532,pw533]⟩

private def pw534 := cornerPower qLo qHi (18354823/33554432:ℚ) (3843618853264,3843618853292) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (21491065/33554432:ℚ) (4935401728691,4935401728717) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (13111943/33554432:ℚ) (2255298354359,2255298354384) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (14151033/33554432:ℚ) (2545069757910,2545069757936) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw74,pw529,![pw534,pw535,pw536,pw537]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw56.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011011100 : CornerCheck form profiles criticalQ box_10011011100 :=
  cornerCheck_leaf box_10011011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt136 pt129 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_10011011101 : RayRectangle := box_1001101110.half false true

private def pw538 := cornerPower qLo qHi (38317407/67108864:ℚ) (4113825282631,4113825282658) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (41374369/67108864:ℚ) (4646019176957,4646019176984) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (25734495/67108864:ℚ) (2188954800866,2188954800891) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (28791457/67108864:ℚ) (2615173666633,2615173666659) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw15,pw529,![pw538,pw539,pw540,pw541]⟩

private theorem check_10011011101 : CornerCheck form profiles criticalQ box_10011011101 :=
  cornerCheck_leaf box_10011011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt137 pt134 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_1001101110 : CornerCheck form profiles criticalQ box_1001101110 :=
  cornerCheck_split box_1001101110 false check_10011011100 check_10011011101

private def box_1001101111 : RayRectangle := box_100110111.half true true

private def pw542 := cornerPower qLo qHi (10095423/16777216:ℚ) (4470587529940,4470587529967) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (10876097/16777216:ℚ) (5030785999000,5030785999026) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (5901119/16777216:ℚ) (1908828726026,1908828726050) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (6681793/16777216:ℚ) (2324285058635,2324285058661) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw542,pw543,pw544,pw545]⟩

private def pw546 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw546.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw546 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001101111 : CornerCheck form profiles criticalQ box_1001101111 :=
  cornerCheck_leaf box_1001101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt135 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_100110111 : CornerCheck form profiles criticalQ box_100110111 :=
  cornerCheck_split box_100110111 true check_1001101110 check_1001101111

private theorem check_10011011 : CornerCheck form profiles criticalQ box_10011011 :=
  cornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : CornerCheck form profiles criticalQ box_1001101 :=
  cornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw547 := cornerPower qLo qHi (10551947/16777216:ℚ) (4795221686300,4795221686327) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (14613877/16777216:ℚ) (8034788472608,8034788472623) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (4260491/16777216:ℚ) (1139029141806,1139029141826) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (4128117/16777216:ℚ) (1083449608772,1083449608791) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw547,pw548,pw549,pw550]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt103 pt107 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw551 := cornerPower qLo qHi (3039927/4194304:ℚ) (6003816273720,6003816273744) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (3251529/4194304:ℚ) (6679548290125,6679548290146) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (942775/4194304:ℚ) (938739584587,938739584605) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (1154377/4194304:ℚ) (1293975673839,1293975673860) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw551,pw552,pw553,pw554]⟩

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_leaf box_1001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt140 pt139 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw555 := cornerPower qLo qHi (1713095/8388608:ℚ) (806345141360,806345141376) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (15064121/8388608:ℚ) (25291983479800,25291983479961) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw555,pw556,pw555,pw555]⟩

private def pw557 := cornerPower qLo qHi (4928617/8388608:ℚ) (4304566347694,4304566347722) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (11848599/8388608:ℚ) (17286540244416,17286540244483) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (734313/8388608:ℚ) (210577955037,210577955046) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw557,pw558,pw559,pw559]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt142 pt99 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw560 := cornerPower qLo qHi (3268189/4194304:ℚ) (6733873740692,6733873740713) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (5120419/4194304:ℚ) (13719238946013,13719238946045) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (122461/4194304:ℚ) (36950312464,36950312469) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw560,pw561,pw562,pw562]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt143 pt103 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw563 := cornerPower qLo qHi (8144139/8388608:ℚ) (9542047977660,9542047977666) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (8633077/8388608:ℚ) (10465826701440,10465826701446) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (244469/8388608:ℚ) (36842051360,36842051365) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw563,pw564,pw565,pw565]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt144 pt141 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def pw566 := cornerPower qLo qHi (66085127/134217728:ℚ) (3253099034010,3253099034038) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (70229753/134217728:ℚ) (3582348989274,3582348989302) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (62939399/134217728:ℚ) (3011105528456,3011105528483) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (69181177/134217728:ℚ) (3497945381403,3497945381431) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw216,pw76,![pw566,pw567,pw568,pw569]⟩

private theorem check_110000000000000 : CornerCheck form profiles criticalQ box_110000000000000 :=
  cornerCheck_leaf box_110000000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt122 pt73 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def pw570 := cornerPower qLo qHi (133778015/268435456:ℚ) (3316041516409,3316041516436) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (138851745/268435456:ℚ) (3517575317391,3517575317419) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (125389407/268435456:ℚ) (2992572176545,2992572176573) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw570,pw571,pw572,pw571]⟩

private theorem check_110000000000001 : CornerCheck form profiles criticalQ box_110000000000001 :=
  cornerCheck_leaf box_110000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt146 pt74 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11000000000000 : CornerCheck form profiles criticalQ box_11000000000000 :=
  cornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def pw573 := cornerPower qLo qHi (33960575/67108864:ℚ) (3397507322235,3397507322263) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (35245441/67108864:ℚ) (3603483521868,3603483521895) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (30814847/67108864:ℚ) (2912401051214,2912401051241) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (34196865/67108864:ℚ) (3435050562488,3435050562515) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw76,pw74,![pw573,pw574,pw575,pw576]⟩

private theorem check_11000000000001 : CornerCheck form profiles criticalQ box_11000000000001 :=
  cornerCheck_leaf box_11000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt123 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def pw577 := cornerPower qLo qHi (136993537/268435456:ℚ) (3443256470574,3443256470601) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (135636223/268435456:ℚ) (3389341853711,3389341853738) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (124410625/268435456:ℚ) (2955632336776,2955632336803) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (139830527/268435456:ℚ) (3556956670805,3556956670833) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw74,pw76,![pw577,pw578,pw579,pw580]⟩

private theorem check_11000000000010 : CornerCheck form profiles criticalQ box_11000000000010 :=
  cornerCheck_leaf box_11000000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt147 pt76 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def pw581 := cornerPower qLo qHi (69528911/134217728:ℚ) (3525853385968,3525853385996) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (68883121/134217728:ℚ) (3474089580183,3474089580211) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (61140303/134217728:ℚ) (2875831032510,2875831032537) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw581,pw582,pw583,pw582]⟩

private theorem check_11000000000011 : CornerCheck form profiles criticalQ box_11000000000011 :=
  cornerCheck_leaf box_11000000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt148 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def box_11000000000100 : RayRectangle := box_1100000000010.half true false

private def pw584 := cornerPower qLo qHi (137906585/268435456:ℚ) (3479700541951,3479700541978) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (143111783/268435456:ℚ) (3690154359152,3690154359180) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (121129369/268435456:ℚ) (2833036290541,2833036290568) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (134723175/268435456:ℚ) (3353251131064,3353251131091) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw76,pw444,![pw584,pw585,pw586,pw587]⟩

private theorem check_11000000000100 : CornerCheck form profiles criticalQ box_11000000000100 :=
  cornerCheck_leaf box_11000000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt126 pt148 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11000000000101 : RayRectangle := box_1100000000010.half true true

private def pw588 := cornerPower qLo qHi (69985435/134217728:ℚ) (3562616636252,3562616636280) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (72620901/134217728:ℚ) (3777583097349,3777583097377) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (59499675/134217728:ℚ) (2754483750044,2754483750071) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (66329445/134217728:ℚ) (3272181615471,3272181615498) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw76,pw54,![pw588,pw589,pw590,pw591]⟩

private theorem check_11000000000101 : CornerCheck form profiles criticalQ box_11000000000101 :=
  cornerCheck_leaf box_11000000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt127 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1100000000010 : CornerCheck form profiles criticalQ box_1100000000010 :=
  cornerCheck_split box_1100000000010 true check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def pw592 := cornerPower qLo qHi (17898299/33554432:ℚ) (3693203977998,3693203978025) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (17753285/33554432:ℚ) (3645890058779,3645890058806) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (14752571/33554432:ℚ) (2718661458865,2718661458891) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (16704709/33554432:ℚ) (3310529485265,3310529485293) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw74,pw54,![pw592,pw593,pw594,pw595]⟩

private theorem check_1100000000011 : CornerCheck form profiles criticalQ box_1100000000011 :=
  cornerCheck_leaf box_1100000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt152 pt150 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def pw596 := cornerPower qLo qHi (72744433/134217728:ℚ) (3787772924713,3787772924740) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (65667599/134217728:ℚ) (3220583254476,3220583254504) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (60161521/134217728:ℚ) (2803204061048,2803204061075) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (69861903/134217728:ℚ) (3552654887886,3552654887914) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw54,pw74,![pw596,pw597,pw598,pw599]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt150 pt78 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def pw600 := cornerPower qLo qHi (37404359/67108864:ℚ) (3959543435946,3959543435974) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (33898809/67108864:ℚ) (3387718674683,3387718674711) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (29015751/67108864:ℚ) (2647537570250,2647537570277) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw600,pw601,pw602,pw601]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def box_110000000100 : RayRectangle := box_11000000010.half true false

private def box_1100000001000 : RayRectangle := box_110000000100.half false false

private def box_11000000010000 : RayRectangle := box_1100000001000.half false false

private def pw603 := cornerPower qLo qHi (138363109/268435456:ℚ) (3497975633934,3497975633962) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (146849563/268435456:ℚ) (3844074356431,3844074356459) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (119488741/268435456:ℚ) (2772459721657,2772459721684) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (132169499/268435456:ℚ) (3253069581062,3253069581089) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw216,pw54,![pw603,pw604,pw605,pw606]⟩

private def pw607 := cornerPower qLo qHi (142491679/268435456:ℚ) (3664843808498,3664843808526) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (151109601/268435456:ℚ) (4022314861166,4022314861194) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (115228703/268435456:ℚ) (2617436972386,2617436972413) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (128040929/268435456:ℚ) (3093490041411,3093490041438) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw216,pw61,![pw607,pw608,pw609,pw610]⟩

private theorem check_11000000010000 : CornerCheck form profiles criticalQ box_11000000010000 :=
  cornerCheck_leaf box_11000000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt133 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11000000010001 : RayRectangle := box_1100000001000.half false true

private def pw611 := cornerPower qLo qHi (9006215/16777216:ℚ) (3730599763807,3730599763835) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (9343865/16777216:ℚ) (3954695838583,3954695838611) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (7171207/16777216:ℚ) (2599839495925,2599839495952) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (8033145/16777216:ℚ) (3112251208384,3112251208411) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw76,pw61,![pw611,pw612,pw613,pw614]⟩

private theorem check_11000000010001 : CornerCheck form profiles criticalQ box_11000000010001 :=
  cornerCheck_leaf box_11000000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt157 pt152 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_1100000001000 : CornerCheck form profiles criticalQ box_1100000001000 :=
  cornerCheck_split box_1100000001000 false check_11000000010000 check_11000000010001

private def box_1100000001001 : RayRectangle := box_110000000100.half false true

private def pw615 := cornerPower qLo qHi (73657481/134217728:ℚ) (3863401414883,3863401414911) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (73143159/134217728:ℚ) (3820731837188,3820731837216) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (56880265/134217728:ℚ) (2564776174445,2564776174471) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (64754551/134217728:ℚ) (3149898976479,3149898976506) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw74,pw61,![pw615,pw616,pw617,pw618]⟩

private theorem check_1100000001001 : CornerCheck form profiles criticalQ box_1100000001001 :=
  cornerCheck_leaf box_1100000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt158 pt153 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_110000000100 : CornerCheck form profiles criticalQ box_110000000100 :=
  cornerCheck_split box_110000000100 false check_1100000001000 check_1100000001001

private def box_110000000101 : RayRectangle := box_11000000010.half true true

private def pw619 := cornerPower qLo qHi (37860883/67108864:ℚ) (4036412301361,4036412301389) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (37636589/67108864:ℚ) (3998577831442,3998577831470) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (27375123/67108864:ℚ) (2414225691905,2414225691931) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (31345133/67108864:ℚ) (2992236468192,2992236468219) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw74,pw35,![pw619,pw620,pw621,pw622]⟩

private theorem check_110000000101 : CornerCheck form profiles criticalQ box_110000000101 :=
  cornerCheck_leaf box_110000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt134 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11000000010 : CornerCheck form profiles criticalQ box_11000000010 :=
  cornerCheck_split box_11000000010 true check_110000000100 check_110000000101

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private def pw623 := cornerPower qLo qHi (9867161/16777216:ℚ) (4311439235248,4311439235276) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (9007207/16777216:ℚ) (3731251063694,3731251063721) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (6721433/16777216:ℚ) (2346177858671,2346177858696) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (7958631/16777216:ℚ) (3066619729679,3066619729706) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw54,pw35,![pw623,pw624,pw625,pw626]⟩

private theorem check_11000000011 : CornerCheck form profiles criticalQ box_11000000011 :=
  cornerCheck_leaf box_11000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt160 pt155 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pw627 := cornerPower qLo qHi (40619881/67108864:ℚ) (4512454233360,4512454233387) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (30683287/67108864:ℚ) (2892718062138,2892718062165) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (28036969/67108864:ℚ) (2507389628539,2507389628565) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (34877591/67108864:ℚ) (3544057087404,3544057087432) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw35,pw54,![pw627,pw628,pw629,pw630]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt155 pt80 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw631 := cornerPower qLo qHi (21342083/33554432:ℚ) (4881284560609,4881284560636) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (16406653/33554432:ℚ) (3217397816014,3217397816041) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (12953475/33554432:ℚ) (2212249951768,2212249951794) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw631,pw632,pw633,pw632]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt161 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def box_1100000100 : RayRectangle := box_110000010.half true false

private def box_11000001000 : RayRectangle := box_1100000100.half false false

private def pw634 := cornerPower qLo qHi (2495323/4194304:ℚ) (4390747253741,4390747253768) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (2485413/4194304:ℚ) (4363141520896,4363141520923) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (1577819/4194304:ℚ) (2123345206973,2123345206998) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (1830053/4194304:ℚ) (2685978124109,2685978124136) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw74,pw529,![pw634,pw635,pw636,pw637]⟩

private theorem check_11000001000 : CornerCheck form profiles criticalQ box_11000001000 :=
  cornerCheck_leaf box_11000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt138 pt160 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11000001001 : RayRectangle := box_1100000100.half false true

private def pw638 := cornerPower qLo qHi (41532929/67108864:ℚ) (4674271132004,4674271132031) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (38158847/67108864:ℚ) (4086876688732,4086876688760) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (24755713/67108864:ℚ) (2058475445299,2058475445324) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (29770239/67108864:ℚ) (2757478246472,2757478246499) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw54,pw529,![pw638,pw639,pw640,pw641]⟩

private theorem check_11000001001 : CornerCheck form profiles criticalQ box_11000001001 :=
  cornerCheck_leaf box_11000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt164 pt161 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_1100000100 : CornerCheck form profiles criticalQ box_1100000100 :=
  cornerCheck_split box_1100000100 false check_11000001000 check_11000001001

private def box_1100000101 : RayRectangle := box_110000010.half true true

private def pw642 := cornerPower qLo qHi (21798607/33554432:ℚ) (5047810025026,5047810025052) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (20144433/33554432:ℚ) (4454310448457,4454310448484) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (11312847/33554432:ℚ) (1784907075658,1784907075681) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (13852977/33554432:ℚ) (2460631977576,2460631977602) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw54,pw13,![pw642,pw643,pw644,pw645]⟩

private theorem check_1100000101 : CornerCheck form profiles criticalQ box_1100000101 :=
  cornerCheck_leaf box_1100000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt139 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_split box_110000010 true check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw646 := cornerPower qLo qHi (731449/1048576:ℚ) (5650497966671,5650497966695) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (579271/1048576:ℚ) (3904149450585,3904149450613) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (338233/1048576:ℚ) (1664082634582,1664082634605) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (448199/1048576:ℚ) (2599826279905,2599826279931) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw646,pw647,pw648,pw649]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt166 pt163 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pw650 := cornerPower qLo qHi (24557605/33554432:ℚ) (6097282687258,6097282687281) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (13191131/33554432:ℚ) (2276924600477,2276924600503) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (11974693/33554432:ℚ) (1953224923188,1953224923213) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (17385435/33554432:ℚ) (3526884564956,3526884564983) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw650,pw651,pw652,pw653]⟩

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_leaf box_11000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt163 pt82 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw654 := cornerPower qLo qHi (13310945/16777216:ℚ) (6929371141399,6929371141419) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (7660575/16777216:ℚ) (2886595973611,2886595973638) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (4922337/16777216:ℚ) (1431958773999,1431958774021) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw654,pw655,pw656,pw655]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt167 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def pw657 := cornerPower qLo qHi (13767469/16777216:ℚ) (7309807578546,7309807578565) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (11398355/16777216:ℚ) (5419012012953,5419012012979) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (3281709/16777216:ℚ) (753119938684,753119938700) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (5106899/16777216:ℚ) (1517985442731,1517985442753) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw657,pw658,pw659,pw660]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt141 pt167 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw661 := cornerPower qLo qHi (7687615/8388608:ℚ) (8708285434860,8708285434871) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (4895297/8388608:ℚ) (4258533491563,4258533491590) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (1396159/8388608:ℚ) (583045564750,583045564765) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (2798145/8388608:ℚ) (1754925484300,1754925484323) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw661,pw662,pw663,pw664]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt170 pt169 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw665 := cornerPower qLo qHi (30988649/33554432:ℚ) (8815438222221,8815438222232) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (6760087/33554432:ℚ) (789199653245,789199653261) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (10017129/33554432:ℚ) (1471919933543,1471919933565) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (19342999/33554432:ℚ) (4176722582828,4176722582856) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw665,pw666,pw667,pw668]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt168 pt85 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw669 := cornerPower qLo qHi (16526467/16777216:ℚ) (9764152259912,9764152259916) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (4445053/16777216:ℚ) (1218219513372,1218219513392) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (3943555/16777216:ℚ) (1007685178293,1007685178312) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (8639357/16777216:ℚ) (3492631971385,3492631971413) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw669,pw670,pw671,pw672]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt169 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def pw673 := cornerPower qLo qHi (580961/524288:ℚ) (11766653667072,11766653667088) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (205471/524288:ℚ) (2265721539271,2265721539296) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (56673/524288:ℚ) (294184098049,294184098059) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw673,pw674,pw675,pw674]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt169 pt171 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw676 := cornerPower qLo qHi (22957511/16777216:ℚ) (16439161690420,16439161690478) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (1985991/16777216:ℚ) (339740795747,339740795758) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (10596921/16777216:ℚ) (4827655448736,4827655448762) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw676,pw677,pw677,pw678]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt173 pt87 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw679 := cornerPower qLo qHi (6255449/4194304:ℚ) (18842878351625,18842878351708) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (36007/4194304:ℚ) (5309270256,5309270260) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (2133159/4194304:ℚ) (3424497696703,3424497696730) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw679,pw680,pw680,pw681]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt173 pt174 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def pw682 := cornerPower qLo qHi (2437975/2097152:ℚ) (12695666332539,12695666332562) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (1756329/2097152:ℚ) (7549527828498,7549527828515) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (183465/2097152:ℚ) (210372095730,210372095739) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw682,pw683,pw684,pw684]⟩

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_leaf box_11100 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt145 pt171 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half false true

private def pw685 := cornerPower qLo qHi (11359661/8388608:ℚ) (16169652387787,16169652387842) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (5417555/8388608:ℚ) (5000770284263,5000770284290) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (1223251/8388608:ℚ) (472819149500,472819149513) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw685,pw686,pw687,pw687]⟩

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_leaf box_11101 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt177 pt174 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def pw688 := cornerPower qLo qHi (14575183/8388608:ℚ) (24003287498264,24003287498408) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (2202033/8388608:ℚ) (1200463748271,1200463748291) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw688,pw689,pw689,pw689]⟩

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_leaf box_1111 qloPos qBounds.1 qBounds.2 qOne.le
    pt174 pt178 pt176 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(43/160:ℚ), (39/160:ℚ), (39/160:ℚ), (39/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (37/160:ℚ), (37/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (43/160:ℚ), (31/160:ℚ)], ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(333366723/1000000000:ℚ), (13332601/40000000:ℚ), (83329563/250000000:ℚ)], ![(82956159/250000000:ℚ), (13371129/40000000:ℚ), (333897139/1000000000:ℚ)], ![(332052297/1000000000:ℚ), (166202189/500000000:ℚ), (13421733/40000000:ℚ)], ![(333186949/1000000000:ℚ), (83452073/250000000:ℚ), (333004759/1000000000:ℚ)], ![(329016593/1000000000:ℚ), (167819649/500000000:ℚ), (335344109/1000000000:ℚ)], ![(330226273/1000000000:ℚ), (166213041/500000000:ℚ), (67469529/200000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaSeamLowBoxChart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(43/160:ℚ), (39/160:ℚ), (39/160:ℚ), (39/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (37/160:ℚ), (37/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (43/160:ℚ), (31/160:ℚ)], ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(333366723/1000000000:ℚ), (13332601/40000000:ℚ), (83329563/250000000:ℚ)], ![(82956159/250000000:ℚ), (13371129/40000000:ℚ), (333897139/1000000000:ℚ)], ![(332052297/1000000000:ℚ), (166202189/500000000:ℚ), (13421733/40000000:ℚ)], ![(333186949/1000000000:ℚ), (83452073/250000000:ℚ), (333004759/1000000000:ℚ)], ![(329016593/1000000000:ℚ), (167819649/500000000:ℚ), (335344109/1000000000:ℚ)], ![(330226273/1000000000:ℚ), (166213041/500000000:ℚ), (67469529/200000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 1 HlawkaSeamLowBoxChart1.center x y,?_⟩
  intro j
  have H := HlawkaSeamLowBoxChart1.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

