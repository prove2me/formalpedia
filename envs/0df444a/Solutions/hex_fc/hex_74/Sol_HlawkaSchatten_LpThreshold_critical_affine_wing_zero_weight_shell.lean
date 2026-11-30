-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_affine_wing_zero_weight_shell
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T15:20:00.814888+00:00
-- url     : https://prove2.me/submissions/d4487d17-15f6-4c17-8c98-0f237f63ea60

import Theorems.hex_f9.hex_ec.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_0_group_0
import Theorems.hex_b6.hex_73.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_0_group_1
import Theorems.hex_f4.hex_89.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_0_group_2
import Theorems.hex_4f.hex_18.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_0_group_3
import Theorems.hex_d7.hex_50.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_0_group_4
import Theorems.hex_1b.hex_a5.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_0_group_5
import Theorems.hex_da.hex_cf.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_1_group_0
import Theorems.hex_f7.hex_ab.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_1_group_1
import Theorems.hex_4e.hex_ae.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_1_group_2
import Theorems.hex_f0.hex_82.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_2_group_0
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 15000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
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
open Set
theorem moment_strictConvex {q : ℝ} (hq : 1 < q) : StrictConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ hab s t hs ht hst
  simp only [smul_eq_mul,moment]
  have hnorm : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul,abs_of_pos hs,abs_of_pos ht] using abs_add_le (s*a) (t*b)
  by_cases he : |a|=|b|
  · obtain heq | hop := abs_eq_abs.mp he
    · exact (hab heq).elim
    have ha : a≠0 := by
      rintro rfl
      exfalso
      apply hab
      linarith only [hop]
    have hc : |s-t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hr : |s*a+t*b| < |a| := by
      rw [show b = -a by linarith only [hop],show s*a+t*(-a)=(s-t)*a by ring,abs_mul]
      exact mul_lt_of_lt_one_left (abs_pos.mpr ha) hc
    calc
      _ < |a|^q := Real.rpow_lt_rpow (abs_nonneg _) hr (zero_lt_one.trans hq)
      _ = _ := by rw [← he,←add_mul,hst,one_mul]
  · exact (Real.rpow_le_rpow (abs_nonneg _) hnorm (zero_le_one.trans hq.le)).trans_lt
      ((strictConvexOn_rpow hq).2 (show |a|∈Ici 0 from abs_nonneg a) (show |b|∈Ici 0 from abs_nonneg b)
        he hs ht hst)

theorem paired_mean_strict {q a b m : ℝ} (hq : 1 < q) (ham : a<m) (hmb : m<b) :
    moment q m + moment q (a+b-m) < moment q a + moment q b := by
  have hab : 0 < b-a := sub_pos.mpr (ham.trans hmb)
  let t := (m-a)/(b-a)
  have h0 : 0 < t := div_pos (sub_pos.mpr ham) hab
  have h1 : t < 1 := (div_lt_one hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_strictConvex hq).2 (mem_univ a) (mem_univ b) (ham.trans hmb).ne
    (sub_pos.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_strictConvex hq).2 (mem_univ a) (mem_univ b) (ham.trans hmb).ne
    h0 (sub_pos.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul,ha] at hC
  simp only [smul_eq_mul,hb] at hD
  linarith only [hC,hD]

theorem signedMoment_strictMono {q : ℝ} (hq : 1 < q) : StrictMono (signedMoment q) := by
  intro a b hab
  have hp : 0<q-1 := sub_pos.mpr hq
  unfold signedMoment
  by_cases ha : 0≤a
  · rw [if_pos ha,if_pos (ha.trans hab.le)]
    exact Real.rpow_lt_rpow ha hab hp
  by_cases hb : 0≤b
  · rw [if_neg ha,if_pos hb]
    exact (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (lt_of_not_ge ha)) _)).trans_le
      (Real.rpow_nonneg hb _)
  · rw [if_neg ha,if_neg hb]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr (le_of_not_ge hb)) (neg_lt_neg hab) hp)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem strict_improvement_of_derivative {f : ℝ → ℝ} {m s : ℝ}
    (h : HasDerivAt f s m) (hs : s≠0) : ∃ t, f t < f m := by
  by_contra! e
  exact hs ((show IsLocalMin f m from Filter.Eventually.of_forall e).hasDerivAt_eq_zero h)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def halfNormalized : Set (Fin 3 → ℝ) :=
  Icc (fun _ => -1) (fun _ => 1) ∩ ⋃ i : Fin 3, {x | x i=1}

theorem halfNormalized_compact : IsCompact halfNormalized :=
  isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun i =>
    isClosed_eq (continuous_apply i) continuous_const)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def halfRayWeights (r : ℝ) (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons r (fun i => (1-r)*u i)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem rayPoint_mem_same_interval {a b x y : ℝ} {main : Fin 3}
    (hA : a≤1) (hB : 1≤b) (hx : a≤x ∧ x≤b) (hy : a≤y ∧ y≤b) (i : Fin 3) :
    a≤rayPoint main x y i ∧ rayPoint main x y i≤b := by
  fin_cases main <;> fin_cases i <;> first
    | exact ⟨hA,hB⟩
    | exact hx
    | exact hy
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem hasDerivAt_signedMoment_away (q : ℝ) {x : ℝ} (hx : x≠0) :
    HasDerivAt (signedMoment q) ((q-1)*|x|^(q-2)) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have H := ((Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl (neg_ne_zero.mpr hx))).comp x
      (hasDerivAt_id x).neg).neg
    simp only [Function.comp_apply,id_eq,neg_mul,one_mul,mul_neg,mul_one,neg_neg,
      show q-1-1=q-2 by ring] at H
    rw [abs_of_neg h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_neg (not_le.mpr hy)
  · have H := Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hx)
    rw [show q-1-1=q-2 by ring] at H
    rw [abs_of_pos h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_pos (show (0:ℝ)≤y from hy.le)

noncomputable def momentRayValue {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*moment q (x i+t*y i)

noncomputable def momentRaySlope {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*(q*signedMoment q (x i+t*y i)*y i)

noncomputable def momentRayCurvature {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*|x i+t*y i|^(q-2)*(y i)^2

theorem hasDerivAt_momentRayValue {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w x y : ι → ℝ) (t : ℝ) :
    HasDerivAt (momentRayValue q w x y) (momentRaySlope q w x y t) t := by
  apply HasDerivAt.fun_sum (u:=Finset.univ)
  intro i _
  have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
  exact ((hasDerivAt_moment hq _).comp t ha).const_mul (w i)
end HlawkaSchatten.Threshold
end

section
open Filter Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

private abbrev ZeroQuery := (ℝ × (Fin 3 → ℝ)) × (Fin 3 → ℝ)

def zeroCoefficients (β : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (1-r)*u i+r*β u i

noncomputable def zeroTrial (q : ℝ) (p : ZeroQuery) (s : ℝ) : ℝ :=
  p.1.1*moment q ((∑ i,p.2 i)-s)+(1-p.1.1)*(∑ i,p.1.2 i*moment q (p.2 i-s))

noncomputable def zeroBudget (q : ℝ) (β : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ZeroQuery) : ℝ :=
  ∑ i,zeroCoefficients β p.1.1 p.1.2 i*moment q (p.2 i)

private def zeroShellGood (q : ℝ) (β : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ZeroQuery) : Prop :=
  (∀ i,0≤zeroCoefficients β p.1.1 p.1.2 i) ∧
    (0≤p.1.1 → ∃ s,zeroTrial q p s≤zeroBudget q β p)

private theorem zeroTrial_is_ray {q r s : ℝ} {u x : Fin 3 → ℝ} :
    (∑ i,halfRayWeights r u i * moment q ((signCenters (x 0) (x 1) (x 2) i-
      (-(∑ j,x j)+2*s))/2))=zeroTrial q ((r,u),x) s := by
  have hr (i : Fin 4) : (signCenters (x 0) (x 1) (x 2) i-(-(∑ j,x j)+2*s))/2 =
      (Fin.cons ((∑ j,x j)-s) (fun j => x j-s) : Fin 4 → ℝ) i := by
    fin_cases i <;> simp only [Fin.sum_univ_three] <;>
      first
      | change (x 0+x 1+x 2-(-(x 0+x 1+x 2)+2*s))/2 = x 0+x 1+x 2-s; ring
      | change (x 0-x 1-x 2-(-(x 0+x 1+x 2)+2*s))/2 = x 0-s; ring
      | change (-x 0+x 1-x 2-(-(x 0+x 1+x 2)+2*s))/2 = x 1-s; ring
      | change (-x 0-x 1+x 2-(-(x 0+x 1+x 2)+2*s))/2 = x 2-s; ring
  simp_rw [hr]
  rw [Fin.sum_univ_succ]
  simp only [zeroTrial,halfRayWeights,Fin.cons_zero,Fin.cons_succ,Finset.mul_sum,mul_assoc]

private theorem zeroTrial_derivative {q : ℝ} {u x : Fin 3 → ℝ} (hq : 1<q) :
    HasDerivAt (zeroTrial q ((0,u),x)) (-(q*(∑ i,u i*signedMoment q (x i)))) 0 := by
  have H := hasDerivAt_momentRayValue hq u x (fun _ => (-1:ℝ)) 0
  unfold momentRayValue momentRaySlope at H
  convert H using 1
  · funext s
    simp [zeroTrial,sub_eq_add_neg]
  · simp only [zero_mul,add_zero,mul_neg,mul_one,Finset.sum_neg_distrib,neg_inj]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem zeroShell_point {q : ℝ} {β : (Fin 3 → ℝ) → Fin 3 → ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hβ : Continuous β) (hu : ∀ i,0<u i)
    (hFirst : (∑ i,u i*signedMoment q (x i))=0 →
      moment q (∑ i,x i)<∑ i,β u i*moment q (x i)) :
    (((0,u),x) : ZeroQuery) ∈ interior {p | zeroShellGood q β p} := by
  let z : ZeroQuery := ((0,u),x)
  apply mem_interior_iff_mem_nhds.mpr
  have hm : Continuous (moment q) := by
    unfold moment
    exact (Real.continuous_rpow_const (zero_lt_one.trans hq).le).comp continuous_abs
  have hβi (i : Fin 3) : Continuous (fun p : ZeroQuery => β p.1.2 i) :=
    (continuous_apply i).comp (hβ.comp continuous_fst.snd)
  have ha (i : Fin 3) : Continuous (fun p : ZeroQuery => zeroCoefficients β p.1.1 p.1.2 i) := by
    unfold zeroCoefficients
    fun_prop
  have hPos (i : Fin 3) : ∀ᶠ p : ZeroQuery in 𝓝 z, 0<zeroCoefficients β p.1.1 p.1.2 i := by
    have hZero : ContinuousAt (fun _ : ZeroQuery => (0:ℝ)) z := continuousAt_const
    exact hZero.eventually_lt (ha i).continuousAt (by simpa [z,zeroCoefficients] using hu i)
  by_cases hEq : (∑ i,u i*signedMoment q (x i))=0
  · have hInner : Continuous (fun p : ZeroQuery => moment q (∑ i,p.2 i)) := hm.comp (by fun_prop)
    have hOuter : Continuous (fun p : ZeroQuery => ∑ i,β p.1.2 i*moment q (p.2 i)) := by fun_prop
    have hAt : moment q (∑ i,z.2 i)<∑ i,β z.1.2 i*moment q (z.2 i) := hFirst hEq
    have hOrder := hInner.continuousAt.eventually_lt hOuter.continuousAt hAt
    filter_upwards [eventually_all.mpr hPos,hOrder] with p hP hV
    refine ⟨fun i => (hP i).le,fun hr => ⟨0,?_⟩⟩
    unfold zeroTrial zeroBudget zeroCoefficients
    simp only [sub_zero,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    have H := mul_le_mul_of_nonneg_left hV.le hr
    linarith only [H]
  · obtain ⟨s,hs⟩ := strict_improvement_of_derivative (zeroTrial_derivative hq)
      (neg_ne_zero.mpr (mul_ne_zero (zero_lt_one.trans hq).ne' hEq))
    have hF : Continuous (fun p => zeroTrial q p s) := by unfold zeroTrial; fun_prop
    have hB : Continuous (zeroBudget q β) := by unfold zeroBudget; fun_prop
    have he : zeroTrial q z 0 = zeroBudget q β z := by simp [zeroTrial,zeroBudget,zeroCoefficients,z]
    have hh : zeroTrial q z s < zeroBudget q β z := hs.trans_eq he
    filter_upwards [eventually_all.mpr hPos,hF.continuousAt.eventually_lt hB.continuousAt hh] with p hP hV
    exact ⟨fun i => (hP i).le,fun _ => ⟨s,hV.le⟩⟩

/-- A strict first variation on the stationary rays gives a positive-width neighborhood of a compact zero-face region. -/
theorem zero_scalar_shell {q : ℝ} (hq : 1<q) {U : Set (Fin 3 → ℝ)} (hU : IsCompact U)
    (hu : ∀ u∈U, (∑ i,u i=1) ∧ ∀ i,0<u i)
    (β : (Fin 3 → ℝ) → Fin 3 → ℝ) (hβ : Continuous β) (hSum : ∀ u∈U,∑ i,β u i≤1)
    (hFirst : ∀ u∈U, ∀ x∈halfNormalized, (∑ i,u i*signedMoment q (x i))=0 →
      moment q (∑ i,x i)<∑ i,β u i*moment q (x i)) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ (r : ℝ) (u : Fin 3 → ℝ),
      0≤r → r≤δ → u∈U → ScalarBudget q (halfRayWeights r u) 1 := by
  let K : Set ZeroQuery := (Icc (0:ℝ) (1/4) ×ˢ U) ×ˢ halfNormalized
  let G : Set ZeroQuery := interior {p | zeroShellGood q β p}
  let bad := K ∩ Gᶜ
  have hC : IsCompact bad := ((isCompact_Icc.prod hU).prod halfNormalized_compact).inter_right
    isOpen_interior.isClosed_compl
  have hPos (p : ZeroQuery) (hp : p∈bad) : 0<p.1.1 := by
    have hne : p.1.1≠0 := by
      intro he
      have hGood := zeroShell_point hq hβ (hu p.1.2 hp.1.1.2).2 (hFirst p.1.2 hp.1.1.2 p.2 hp.1.2)
      have eq : p=(((0,p.1.2),p.2) : ZeroQuery) := by
        rcases p with ⟨⟨r,u⟩,x⟩
        change r=0 at he
        subst r
        rfl
      exact hp.2 (eq.symm ▸ hGood)
    exact lt_of_le_of_ne hp.1.1.1.1 hne.symm
  have hR : Continuous (fun p : ZeroQuery => p.1.1) := continuous_fst.fst
  obtain ⟨d,hd,hMin⟩ := hC.exists_forall_le' hR.continuousOn hPos
  let δ : ℝ := min (1/4) (d/2)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ≤1/4 := min_le_left _ _
  have hδ₂ : δ≤d/2 := min_le_right _ _
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro r u hr₀ hr huU
  have hGood (x : Fin 3 → ℝ) (hx : x∈halfNormalized) : zeroShellGood q β ((r,u),x) := by
    have hG : (((r,u),x) : ZeroQuery)∈G := by
      by_contra hn
      have H := hMin ((r,u),x) ⟨⟨⟨⟨hr₀,hr.trans hδ₁⟩,huU⟩,hx⟩,hn⟩
      change d≤r at H
      linarith only [H,hr,hδ₂,hd]
    have hSub : G ⊆ {p : ZeroQuery | zeroShellGood q β p} := interior_subset
    exact hSub hG
  have hone : (fun _ : Fin 3 => (1:ℝ))∈halfNormalized :=
    ⟨⟨fun _ => by norm_num,fun _ => le_rfl⟩,mem_iUnion.mpr ⟨0,rfl⟩⟩
  refine ⟨zeroCoefficients β r u,(hGood _ hone).1,?_,?_⟩
  · simp only [zeroCoefficients,Finset.sum_add_distrib,←Finset.mul_sum,(hu u huU).1,mul_one]
    have H := mul_le_mul_of_nonneg_left (hSum u huU) hr₀
    linarith only [H]
  · intro x
    by_cases hx : x=0
    · subst x
      have hZero (i : Fin 4) : signCenters (0:ℝ) 0 0 i=0 := by
        fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
      exact ⟨0,by simp [moment,hZero,Real.zero_rpow (zero_lt_one.trans hq).ne']⟩
    obtain ⟨a,main,y,z,hy,hz,hx⟩ := ray_normalize x hx
    have hb := rayPoint_mem_same_interval (main:=main) (by norm_num : (-1:ℝ)≤1) le_rfl
      (abs_le.mp hy) (abs_le.mp hz)
    have hOne : rayPoint main y z main=1 := by fin_cases main <;> rfl
    have hNorm : rayPoint main y z∈halfNormalized :=
      ⟨⟨fun i => (hb i).1,fun i => (hb i).2⟩,mem_iUnion.mpr ⟨main,hOne⟩⟩
    obtain ⟨s,hs⟩ := (hGood _ hNorm).2 hr₀
    let shift := -(∑ i,rayPoint main y z i)+2*s
    have H : RayBudget q (halfRayWeights r u) (zeroCoefficients β r u) (rayPoint main y z) shift := by
      unfold RayBudget shift
      rw [zeroTrial_is_ray]
      exact hs
    exact ⟨a*shift,hx.symm ▸ H.scale a⟩


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

def faceWeights (a b : ℝ) : Fin 3 → ℝ := ![a,b,1-a-b]
def faceDirection (a b : ℝ) : Fin 3 → ℝ := ![a,b,-a-b]

def faceCentered (u : Fin 3 → ℝ) (i : Fin 3) : ℝ := 3*u i-1
def faceQuadratic (u : Fin 3 → ℝ) : ℝ := ∑ i,(faceCentered u i)^2
def faceQuadraticSlope (u du : Fin 3 → ℝ) : ℝ := 6*(∑ i,faceCentered u i*du i)

noncomputable def cubicFaceBudget (c1 c3 c2 : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1/3+(c1+c3*faceQuadratic u)*faceCentered u i+c2*((faceCentered u i)^2-faceQuadratic u/3)

noncomputable def cubicFaceSlope (c1 c3 c2 : ℝ) (u du : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (c1+c3*faceQuadratic u)*(3*du i)+c3*faceQuadraticSlope u du*faceCentered u i+
    c2*(6*faceCentered u i*du i-faceQuadraticSlope u du/3)

theorem cubicFaceBudget_mass {u : Fin 3 → ℝ} (hu : ∑ i,u i=1) (c1 c3 c2 : ℝ) :
    ∑ i,cubicFaceBudget c1 c3 c2 u i=1 := by
  have hZ : ∑ i,faceCentered u i=0 := by
    simp [Fin.sum_univ_three,faceCentered] at hu ⊢
    linarith only [hu]
  unfold cubicFaceBudget
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hZ,mul_zero,add_zero]
  change (∑ _ : Fin 3,(1:ℝ)/3)+c2*((∑ i,(faceCentered u i)^2)-(∑ _ : Fin 3,faceQuadratic u/3))=1
  simp only [Fin.sum_univ_three,faceQuadratic]
  ring

theorem cubicFaceBudget_continuous (c1 c3 c2 : ℝ) : Continuous (cubicFaceBudget c1 c3 c2) := by
  apply continuous_pi
  intro i
  simp only [cubicFaceBudget,faceQuadratic,faceCentered]
  fun_prop

theorem hasDerivAt_cubicFaceBudget {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {s : ℝ}
    (hu : ∀ i,HasDerivAt (fun t => u t i) (du i) s) (c1 c3 c2 : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => cubicFaceBudget c1 c3 c2 (u t) i)
      (cubicFaceSlope c1 c3 c2 (u s) du i) s := by
  have hZ (j : Fin 3) : HasDerivAt (fun t => faceCentered (u t) j) (3*du j) s := by
    unfold faceCentered
    exact ((hu j).const_mul 3).sub_const 1
  have hQ : HasDerivAt (fun t => faceQuadratic (u t)) (faceQuadraticSlope (u s) du) s := by
    unfold faceQuadratic faceQuadraticSlope
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum (u:=Finset.univ)
    intro j _
    convert (hZ j).pow 2 using 1 <;> first | rfl | simp <;> ring
  have h := (((hQ.const_mul c3).const_add c1).mul (hZ i)).const_add ((1:ℝ)/3)
  have h' := (((hZ i).pow 2).sub (hQ.div_const 3)).const_mul c2
  convert h.add h' using 1 <;> first | rfl | unfold cubicFaceSlope; simp; ring

noncomputable def variationR (q : ℝ) : ℝ := 1/(q-1)
noncomputable def variationP (q : ℝ) : ℝ := variationR q+1

theorem variationR_gt_one {q : ℝ} (h₁ : 1<q) (h₂ : q<2) : 1<variationR q := by
  unfold variationR
  apply (lt_div_iff₀ (sub_pos.mpr h₁)).mpr
  linarith only [h₂]

theorem variationP_eq {q : ℝ} (hq : 1<q) : q*variationR q=variationP q := by
  unfold variationP variationR
  field_simp [sub_ne_zero.mpr hq.ne']
  ring

noncomputable def firstVariationU (u : Fin 3 → ℝ) (i j : Fin 3) (t : ℝ) : ℝ := t*u i/u j
noncomputable def firstVariationV (u : Fin 3 → ℝ) (i k : Fin 3) (t : ℝ) : ℝ := (1-t)*u i/u k

noncomputable def variationMargin (q c1 c3 c2 : ℝ) (i j k : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let β := cubicFaceBudget c1 c3 c2 u
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)

noncomputable def firstVariationU_slope (u du : Fin 3 → ℝ) (i j : Fin 3) (t dt : ℝ) : ℝ :=
  (dt*u i+t*du i-firstVariationU u i j t*du j)/u j
noncomputable def firstVariationV_slope (u du : Fin 3 → ℝ) (i k : Fin 3) (t dt : ℝ) : ℝ :=
  ((-dt)*u i+(1-t)*du i-firstVariationV u i k t*du k)/u k

noncomputable def variationSlope (q c1 c3 c2 : ℝ) (i j k : Fin 3)
    (u du : Fin 3 → ℝ) (t dt : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let X := U^(variationR q)+V^(variationR q)-1
  let φ := signedMoment q X
  let β := cubicFaceBudget c1 c3 c2 u
  let dβ := cubicFaceSlope c1 c3 c2 u du
  let fU := variationP q*(β j*U-φ)*U^(variationR q-1)
  let fV := variationP q*(β k*V-φ)*V^(variationR q-1)
  dβ i+dβ j*U^(variationP q)+dβ k*V^(variationP q)+
    fU*firstVariationU_slope u du i j t dt+fV*firstVariationV_slope u du i k t dt

noncomputable def faceMarginWith (q : ℝ) (β : Fin 3 → ℝ) (i j k : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)

noncomputable def faceSlopeWith (q : ℝ) (β dβ : Fin 3 → ℝ) (i j k : Fin 3)
    (u du : Fin 3 → ℝ) (t dt : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let X := U^(variationR q)+V^(variationR q)-1
  let φ := signedMoment q X
  let fU := variationP q*(β j*U-φ)*U^(variationR q-1)
  let fV := variationP q*(β k*V-φ)*V^(variationR q-1)
  dβ i+dβ j*U^(variationP q)+dβ k*V^(variationP q)+
    fU*firstVariationU_slope u du i j t dt+fV*firstVariationV_slope u du i k t dt

theorem hasDerivAt_faceMarginWith {q : ℝ} {i j k : Fin 3}
    {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {t : ℝ → ℝ} {dt s : ℝ}
    {β : ℝ → Fin 3 → ℝ} {dβ : Fin 3 → ℝ}
    (hq : 1<q) (hq₂ : q<2) (hU : ∀ i, HasDerivAt (fun t' => u t' i) (du i) s)
    (hβ : ∀ i, HasDerivAt (fun t' => β t' i) (dβ i) s)
    (hT : HasDerivAt t dt s) (hWeights : ∀ i,0<u s i) (ht0 : 0≤t s) (ht1 : t s≤1) :
    HasDerivAt (fun z => faceMarginWith q (β z) i j k (u z) (t z))
      (faceSlopeWith q (β s) dβ i j k (u s) du (t s) dt) s := by
  let r := variationR q
  let p := variationP q
  let U (z : ℝ) := firstVariationU (u z) i j (t z)
  let V (z : ℝ) := firstVariationV (u z) i k (t z)
  let dU := firstVariationU_slope (u s) du i j (t s) dt
  let dV := firstVariationV_slope (u s) du i k (t s) dt
  let X (z : ℝ) := (U z)^r+(V z)^r-1
  have hj := (hWeights j).ne'
  have hk := (hWeights k).ne'
  have hDU : HasDerivAt U dU s := by
    have H := (hT.mul (hU i)).div (hU j) hj
    convert H using 1 <;> first | rfl |
      unfold dU firstVariationU_slope firstVariationU; simp only [Pi.mul_apply]; field_simp [hj] <;> ring
  have hDV : HasDerivAt V dV s := by
    have hT' := (hasDerivAt_const s (1:ℝ)).sub hT
    have H := (hT'.mul (hU i)).div (hU k) hk
    convert H using 1 <;> first | rfl |
      unfold dV firstVariationV_slope firstVariationV; simp only [Pi.mul_apply,Pi.sub_apply]; field_simp [hk] <;> ring
  have hr : 1<r := variationR_gt_one hq hq₂
  have hp : 1≤p := by change 1≤r+1; linarith only [hr]
  have hpEq : q*r=p := variationP_eq hq
  have U₀ : 0≤U s := div_nonneg (mul_nonneg ht0 (hWeights i).le) (hWeights j).le
  have V₀ : 0≤V s := div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hWeights i).le) (hWeights k).le
  have lift {f : ℝ → ℝ} {df e : ℝ} (h : HasDerivAt f df s) (he : 1≤e) :
      HasDerivAt (fun z => (f z)^e) (e*(f s)^(e-1)*df) s :=
    (Real.hasDerivAt_rpow_const (p:=e) (Or.inr he)).comp s h
  have hX := ((lift hDU hr.le).add (lift hDV hr.le)).sub_const 1
  have hMX := (hasDerivAt_moment hq (X s)).comp s hX
  have hfull := (((hβ i).add ((hβ j).mul (lift hDU hp))).add ((hβ k).mul (lift hDV hp))).sub hMX
  have power {x : ℝ} (hx : 0≤x) : x^(p-1)=x*x^(r-1) := by
    have e : p-1=(1:ℝ)+(r-1) := by change r+1-1=1+(r-1); ring
    rw [e,Real.rpow_add' hx (by linarith only [hr]),Real.rpow_one]
  convert hfull using 1 <;> first | rfl | skip
  change _ = dβ i+(dβ j*(U s)^p+β s j*(p*(U s)^(p-1)*dU))+
    (dβ k*(V s)^p+β s k*(p*(V s)^(p-1)*dV))-
    q*signedMoment q (X s)*(r*(U s)^(r-1)*dU+r*(V s)^(r-1)*dV)
  rw [power U₀,power V₀]
  change dβ i+dβ j*(U s)^p+dβ k*(V s)^p+
      p*(β s j*U s-signedMoment q (X s))*(U s)^(r-1)*dU+
      p*(β s k*V s-signedMoment q (X s))*(V s)^(r-1)*dV = _
  linear_combination -((U s)^(r-1)*dU+(V s)^(r-1)*dV)*signedMoment q (X s)*hpEq.symm

theorem hasDerivAt_variationMargin {q c1 c3 c2 : ℝ} {i j k : Fin 3}
    {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {t : ℝ → ℝ} {dt s : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hU : ∀ i, HasDerivAt (fun t' => u t' i) (du i) s)
    (hT : HasDerivAt t dt s) (hWeights : ∀ i,0<u s i) (ht0 : 0≤t s) (ht1 : t s≤1) :
    HasDerivAt (fun z => variationMargin q c1 c3 c2 i j k (u z) (t z))
      (variationSlope q c1 c3 c2 i j k (u s) du (t s) dt) s :=
  hasDerivAt_faceMarginWith hq hq₂ hU (hasDerivAt_cubicFaceBudget hU c1 c3 c2) hT hWeights ht0 ht1


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4000000

def faceChartSecond (i : Fin 3) : Fin 3 := ![1,0,0] i
def faceChartThird (i : Fin 3) : Fin 3 := ![2,2,1] i

theorem faceChart_sum (i : Fin 3) (x : Fin 3 → ℝ) :
    ∑ l,x l=x i+x (faceChartSecond i)+x (faceChartThird i) := by
  fin_cases i <;> simp [Fin.sum_univ_three,faceChartSecond,faceChartThird,Matrix.cons_val_two] <;> ring

private theorem signedMoment_face_zero {q : ℝ} (hq : 1<q) : signedMoment q 0=0 := by
  simp [signedMoment,Real.zero_rpow (sub_ne_zero.mpr hq.ne')]

private theorem signedMoment_face_neg {q : ℝ} (hq : 1<q) (x : ℝ) :
    signedMoment q (-x)=-signedMoment q x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [signedMoment,signedMoment,if_pos (neg_nonneg.mpr h.le),if_neg (not_le.mpr h),neg_neg]
  · simp [signedMoment_face_zero hq]
  · rw [signedMoment,signedMoment,if_neg (not_le.mpr (neg_neg_of_pos h)),if_pos h.le,neg_neg]

private theorem stationary_has_negative {q : ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0) :
    ∃ i,x i<0 := by
  by_contra! hn
  have Hp (i : Fin 3) : 0≤u i*signedMoment q (x i) := mul_nonneg (hu i).le
    (by rw [signedMoment,if_pos (hn i)]; exact Real.rpow_nonneg (hn i) _)
  apply hx
  funext i
  have hIsZero : u i*signedMoment q (x i)=0 := by
    have H := Finset.single_le_sum (f:=fun j => u j*signedMoment q (x j))
      (fun j _ => Hp j) (Finset.mem_univ i)
    rw [he] at H
    exact le_antisymm H (Hp i)
  have hi := (mul_eq_zero.mp hIsZero).resolve_left (hu i).ne'
  exact (signedMoment_strictMono hq).injective (hi.trans (signedMoment_face_zero hq).symm)

private theorem stationary_has_positive {q : ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0) :
    ∃ i,0<x i := by
  have hn : -x≠0 := by simpa using hx
  have hs : (∑ i,u i*signedMoment q ((-x) i))=0 := by
    simp only [Pi.neg_apply,signedMoment_face_neg hq,mul_neg,Finset.sum_neg_distrib,he,neg_zero]
  obtain ⟨i,hi⟩ := stationary_has_negative hq hu hn hs
  exact ⟨i,neg_neg_iff_pos.mp hi⟩

private theorem stationary_face_signs {q : ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0) :
    ∃ (negate : Bool) (i : Fin 3), let y := if negate then -x else x
      y i<0 ∧ 0≤y (faceChartSecond i) ∧ 0≤y (faceChartThird i) := by
  obtain ⟨j,hj⟩ := stationary_has_negative hq hu hx he
  obtain ⟨k,hk⟩ := stationary_has_positive hq hu hx he
  have hp : 0<x 0 ∨ 0<x 1 ∨ 0<x 2 := by
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  by_cases h0 : x 0<0
  · by_cases h1 : x 1<0
    · have h2 : 0<x 2 := by rcases hp with hp | hp | hp <;> linarith only [hp,h0,h1]
      exact ⟨true,2,neg_neg_of_pos h2,neg_nonneg.mpr h0.le,neg_nonneg.mpr h1.le⟩
    · by_cases h2 : x 2<0
      · have h1' : 0<x 1 := by rcases hp with hp | hp | hp <;> linarith only [hp,h0,h2]
        exact ⟨true,1,neg_neg_of_pos h1',neg_nonneg.mpr h0.le,neg_nonneg.mpr h2.le⟩
      · exact ⟨false,0,h0,le_of_not_gt h1,le_of_not_gt h2⟩
  · by_cases h1 : x 1<0
    · by_cases h2 : x 2<0
      · have h0' : 0<x 0 := by rcases hp with hp | hp | hp <;> linarith only [hp,h1,h2]
        exact ⟨true,0,neg_neg_of_pos h0',neg_nonneg.mpr h1.le,neg_nonneg.mpr h2.le⟩
      · exact ⟨false,1,h1,le_of_not_gt h0,le_of_not_gt h2⟩
    · have h2 : x 2<0 := by fin_cases j <;> first | exact hj | contradiction
      exact ⟨false,2,h2,le_of_not_gt h0,le_of_not_gt h1⟩

/-- First-variation margin on a stationary sign chart with an arbitrary budget witness. -/
noncomputable def faceChartMargin (q : ℝ) (β : Fin 3 → ℝ) (i : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let j := faceChartSecond i
  let k := faceChartThird i
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)

private theorem variationMargin_on_face_ray {q : ℝ} {β u x : Fin 3 → ℝ} {i : Fin 3}
    (hq : 1<q) (hu : ∀ l,0<u l)
    (he : (∑ l,u l*signedMoment q (x l))=0) (hi : x i<0)
    (hj : 0≤x (faceChartSecond i)) (hk : 0≤x (faceChartThird i))
    (hMargin : ∀ t∈Icc (0:ℝ) 1,0<faceChartMargin q β i u t) :
    moment q (∑ l,x l)<∑ l,β l*moment q (x l) := by
  let j := faceChartSecond i
  let k := faceChartThird i
  let d := -x i
  have hd : 0<d := neg_pos.mpr hi
  have hD : 0<d^(q-1) := Real.rpow_pos_of_pos hd _
  have hE (l : Fin 3) (hl : 0≤x l) : signedMoment q (x l)=d^(q-1)*(x l/d)^(q-1) := by
    rw [signedMoment,if_pos hl,←Real.mul_rpow hd.le (div_nonneg hl hd.le)]
    rw [mul_div_cancel₀ (x l) hd.ne']
  have hI : signedMoment q (x i)= -(d^(q-1)) := by rw [signedMoment,if_neg (not_le.mpr hi)]
  have hBase : u j*(x j/d)^(q-1)+u k*(x k/d)^(q-1)=u i := by
    have H := he
    rw [faceChart_sum i,hI,hE j hj,hE k hk] at H
    apply mul_left_cancel₀ hD.ne'
    linear_combination H
  let t := u j*(x j/d)^(q-1)/u i
  have hT : t∈Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (hu j).le (Real.rpow_nonneg (div_nonneg hj hd.le) _)) (hu i).le,
      (div_le_one (hu i)).mpr ?_⟩
    have H := mul_nonneg (hu k).le (Real.rpow_nonneg (div_nonneg hk hd.le) (q-1))
    linarith only [hBase,H]
  have hU : firstVariationU u i j t=(x j/d)^(q-1) := by
    unfold firstVariationU t
    field_simp [(hu i).ne',(hu j).ne']
  have hV : firstVariationV u i k t=(x k/d)^(q-1) := by
    unfold firstVariationV t
    field_simp [(hu i).ne',(hu k).ne']
    linarith only [hBase]
  have hInv : (q-1)*variationR q=1 := by
    unfold variationR
    field_simp [sub_ne_zero.mpr hq.ne']
  have hRecover (l : Fin 3) (hl : 0≤x l) :
      ((x l/d)^(q-1))^(variationR q)=x l/d := by
    rw [←Real.rpow_mul (div_nonneg hl hd.le),hInv,Real.rpow_one]
  have hLift (v : ℝ) (hv : 0≤v) : v^(variationP q)=(v^(variationR q))^q := by
    rw [←Real.rpow_mul hv,mul_comm,variationP_eq hq]
  have hScale (s : ℝ) : moment q (d*s)=d^q*moment q s := by
    simp only [moment,abs_mul,abs_of_pos hd,Real.mul_rpow hd.le (abs_nonneg s)]
  have hRatioMoment (l : Fin 3) (hl : 0≤x l) :
      d^q*((x l/d)^(q-1))^(variationP q)=moment q (x l) := by
    rw [hLift _ (Real.rpow_nonneg (div_nonneg hl hd.le) _),hRecover l hl,
      ←abs_of_nonneg (div_nonneg hl hd.le)]
    change d^q*moment q (x l/d)=moment q (x l)
    rw [←hScale,mul_div_cancel₀ _ hd.ne']
  have hM := hMargin t hT
  unfold faceChartMargin at hM
  dsimp only at hM
  rw [hU,hV,hRecover j hj,hRecover k hk] at hM
  have H := mul_pos (Real.rpow_pos_of_pos hd q) hM
  have hTerm (l : Fin 3) (hl : 0≤x l) :
      d^q*(β l*((x l/d)^(q-1))^(variationP q)) =
        β l*moment q (x l) := by
    rw [←mul_assoc,mul_comm (d^q) (β l),mul_assoc,hRatioMoment l hl]
  rw [mul_sub,mul_add,mul_add,hTerm j hj,hTerm k hk,←hScale] at H
  have hsum : d*(x j/d+x k/d-1)=∑ l,x l := by
    rw [mul_sub,mul_add,mul_div_cancel₀ (x j) hd.ne',mul_div_cancel₀ (x k) hd.ne',mul_one,faceChart_sum i]
    dsimp only [d]
    ring
  rw [hsum] at H
  have hxI : moment q (x i)=d^q := by unfold moment d; rw [abs_of_neg hi]
  rw [faceChart_sum i (fun l => β l*moment q (x l)),hxI]
  simpa only [mul_comm (d^q) (β i)] using sub_pos.mp H

theorem first_variation_of_charts {q : ℝ} {β u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0)
    (hChart : ∀ (i : Fin 3) (t : ℝ),t∈Icc (0:ℝ) 1 →
      0<faceChartMargin q β i u t) :
    moment q (∑ i,x i)<∑ i,β i*moment q (x i) := by
  obtain ⟨negate,i,hi,hj,hk⟩ := stationary_face_signs hq hu hx he
  cases negate
  · exact variationMargin_on_face_ray hq hu he hi hj hk (hChart i)
  · have hs : (∑ i,u i*signedMoment q ((-x) i))=0 := by
      simp only [Pi.neg_apply,signedMoment_face_neg hq,mul_neg,Finset.sum_neg_distrib,he,neg_zero]
    have H := variationMargin_on_face_ray hq hu hs hi hj hk (hChart i)
    simpa only [Pi.neg_apply,Finset.sum_neg_distrib,moment_even] using H

theorem cubic_first_variation_of_charts {q c1 c3 c2 : ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0)
    (hChart : ∀ (i : Fin 3) (t : ℝ),t∈Icc (0:ℝ) 1 →
      0<variationMargin q c1 c3 c2 i (faceChartSecond i) (faceChartThird i) u t) :
    moment q (∑ i,x i)<∑ i,cubicFaceBudget c1 c3 c2 u i*moment q (x i) :=
  first_variation_of_charts hq hu hx he hChart


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def faceBoxMidpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2

abbrev FaceBox := Fin 3 → RatInterval

def FaceBox.Contains (b : FaceBox) (v : Fin 3 → ℝ) : Prop := ∀ i,(b i).Contains (v i)

def FaceBox.split (b : FaceBox) (i : Fin 3) (right : Bool) : FaceBox :=
  Function.update b i (if right then ⟨faceBoxMidpoint (b i),(b i).hi⟩ else ⟨(b i).lo,faceBoxMidpoint (b i)⟩)

theorem FaceBox.split_covers {b : FaceBox} {v : Fin 3 → ℝ} (hv : b.Contains v) (i : Fin 3) :
    ∃ side, (b.split i side).Contains v := by
  rcases le_total (v i) (faceBoxMidpoint (b i):ℝ) with h | h
  · refine ⟨false,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [FaceBox.split,RatInterval.Contains] using (show ((b i).lo:ℝ)≤v i ∧ v i≤(faceBoxMidpoint (b i):ℝ) from ⟨(hv i).1,h⟩)
    · simpa [FaceBox.split,Function.update_of_ne he] using hv j
  · refine ⟨true,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [FaceBox.split,RatInterval.Contains] using (show (faceBoxMidpoint (b i):ℝ)≤v i ∧ v i≤((b i).hi:ℝ) from ⟨h,(hv i).2⟩)
    · simpa [FaceBox.split,Function.update_of_ne he] using hv j
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem zero_budget_rotate {q k : ℝ} (w : Fin 4 → ℝ)
    (H : ScalarBudget q (![w 3,w 0,w 1,w 2]) k) : ScalarBudget q w k := by
  obtain ⟨a,ha,hs,H⟩ := H
  refine ⟨![a 2,a 1,a 0],fun i => ?_,?_,?_⟩
  · fin_cases i <;> first | exact ha 2 | exact ha 1 | exact ha 0
  · simp only [Fin.sum_univ_three] at hs ⊢
    change a 2+a 1+a 0≤k
    linarith only [hs]
  · intro x
    let y : Fin 3 → ℝ := ![x 2,-x 1,-x 0]
    obtain ⟨h,hh⟩ := H y
    refine ⟨h,?_⟩
    have h0 : signCenters (y 0) (y 1) (y 2) 0=signCenters (x 0) (x 1) (x 2) 3 := by
      change x 2+-x 1+-x 0= -x 0-x 1+x 2
      ring
    have h1 : signCenters (y 0) (y 1) (y 2) 1=signCenters (x 0) (x 1) (x 2) 0 := by
      change x 2- -x 1- -x 0=x 0+x 1+x 2
      ring
    have h2 : signCenters (y 0) (y 1) (y 2) 2=signCenters (x 0) (x 1) (x 2) 1 := by
      change -x 2+-x 1- -x 0=x 0-x 1-x 2
      ring
    have h3 : signCenters (y 0) (y 1) (y 2) 3=signCenters (x 0) (x 1) (x 2) 2 := by
      change -x 2- -x 1+-x 0= -x 0+x 1-x 2
      ring
    let f (i : Fin 4) := moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)
    simp only [Fin.sum_univ_four,Fin.sum_univ_three,h0,h1,h2,h3] at hh ⊢
    change w 3*f 3+w 0*f 0+w 1*f 1+w 2*f 2≤
      a 0*moment q (x 2)+a 1*moment q (-x 1)+a 2*moment q (-x 0) at hh
    change w 0*f 0+w 1*f 1+w 2*f 2+w 3*f 3≤
      a 2*moment q (x 0)+a 1*moment q (x 1)+a 0*moment q (x 2)
    simp only [moment_even] at hh
    linarith only [hh]
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def seamFaceRegion (lo hi : ℝ) : Set (Fin 3 → ℝ) :=
  {u | (∑ i,u i)=1 ∧ u 2≤u 1 ∧ u 1≤u 0 ∧ (87/1250:ℝ)≤u 2 ∧ lo≤u 0 ∧ u 0≤hi}

theorem seamFaceRegion_positive {lo hi : ℝ} {u : Fin 3 → ℝ} (hu : u∈seamFaceRegion lo hi) :
    ∀ i,0<u i := by
  obtain ⟨_,h2,h1,hmin,_,_⟩ := hu
  intro i
  fin_cases i
  · change 0<u 0
    linarith only [h2,h1,hmin]
  · change 0<u 1
    linarith only [h2,hmin]
  · change 0<u 2
    linarith only [hmin]

theorem seamFaceRegion_compact (lo hi : ℝ) : IsCompact (seamFaceRegion lo hi) := by
  have hc : IsClosed (seamFaceRegion lo hi) := by
    unfold seamFaceRegion
    apply (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
    exact (isClosed_le (continuous_apply 2) (continuous_apply 1)).inter
      ((isClosed_le (continuous_apply 1) (continuous_apply 0)).inter
        ((isClosed_le continuous_const (continuous_apply 2)).inter
          ((isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_le (continuous_apply 0) continuous_const))))
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a:=fun _ : Fin 3 => (0:ℝ)) (b:=fun _ => 1)) hc ?_
  intro u hu
  have hp := seamFaceRegion_positive hu
  have hs := hu.1
  rw [Fin.sum_univ_three] at hs
  refine ⟨fun i => (hp i).le,fun i => ?_⟩
  fin_cases i
  · change u 0≤1
    linarith only [hs,hp 1,hp 2]
  · change u 1≤1
    linarith only [hs,hp 0,hp 2]
  · change u 2≤1
    linarith only [hs,hp 0,hp 1]

theorem seam_face_shell_of_charts {q : ℝ} (hq : 1<q)
    {U : Set (Fin 3 → ℝ)} (hU : IsCompact U) (hu : ∀ u∈U, (∑ i,u i)=1 ∧ ∀ i,0<u i)
    {β : (Fin 3 → ℝ) → Fin 3 → ℝ} (hβ : Continuous β) (hSum : ∀ u∈U,∑ i,β u i≤1)
    (hChart : ∀ u∈U, ∀ i t, t∈Icc (0:ℝ) 1 → 0<faceChartMargin q (β u) i u t) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ w : Fin 4 → ℝ,
      0≤w 3 → w 3≤δ → (fun i : Fin 3 => w i.castSucc/(1-w 3))∈U → ScalarBudget q w 1 := by
  have hFirst (u : Fin 3 → ℝ) (huU : u∈U) (x : Fin 3 → ℝ) (hx : x∈halfNormalized)
      (he : (∑ i,u i*signedMoment q (x i))=0) :
      moment q (∑ i,x i)<∑ i,β u i*moment q (x i) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
    have hx0 : x≠0 := by
      intro hzero
      change x i=1 at hi
      rw [hzero] at hi
      norm_num at hi
    exact first_variation_of_charts hq (hu u huU).2 hx0 he (hChart u huU)
  obtain ⟨δ,hδ,hδ₁,H⟩ := zero_scalar_shell hq hU hu β hβ hSum hFirst
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro w hr hrd hu'
  let r := w 3
  let u : Fin 3 → ℝ := fun i => w i.castSucc/(1-r)
  have hd : 0<1-r := by dsimp [r]; linarith only [hrd,hδ₁]
  have hW : halfRayWeights r u=![w 3,w 0,w 1,w 2] := by
    have h (i : Fin 3) : (1-r)*u i=w i.castSucc := mul_div_cancel₀ _ hd.ne'
    funext i
    fin_cases i
    · rfl
    · exact h 0
    · exact h 1
    · exact h 2
  apply zero_budget_rotate w
  rw [←hW]
  exact H r u hr hrd hu'

noncomputable def seamFaceDepth (u : Fin 3 → ℝ) : ℝ := 1-u 0/max (1/4) (1-u 0)
noncomputable def seamFaceSkew (u : Fin 3 → ℝ) : ℝ := u 2/max (1/4) (1-u 0)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def seamRegularRegion (w : Fin 4 → ℝ) : Prop :=
  1/10≤w 2/(1-w 3) ∧ w 0/(1-w 3)≤47/100
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def seamFaceRatios (h τ : ℝ) : Fin 3 → ℝ := ![1-h,1-τ,τ]
end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable def seamWingBeta (h τ : ℝ) : Fin 3 → ℝ :=
  let a := -239/500-(227/250)*τ+(3277/1000)*h
  let b := 213/500+(713/500)*τ-(3237/1000)*h
  ![a,b,1-a-b]

noncomputable def seamWingBetaSlope (dh dt : ℝ) : Fin 3 → ℝ :=
  let a := -(227/250)*dt+(3277/1000)*dh
  let b := (713/500)*dt-(3237/1000)*dh
  ![a,b,-a-b]

def seamFaceRatiosSlope (dh dt : ℝ) : Fin 3 → ℝ := ![-dh,-dt,dt]

theorem seamWingBeta_sum (h τ : ℝ) : ∑ i,seamWingBeta h τ i=1 := by
  rw [Fin.sum_univ_three]
  let a : ℝ := -239/500-(227/250)*τ+(3277/1000)*h
  let b : ℝ := 213/500+(713/500)*τ-(3237/1000)*h
  change a+b+(1-a-b)=1
  ring

theorem seamWingBeta_continuous : Continuous (fun p : ℝ × ℝ => seamWingBeta p.1 p.2) := by
  apply continuous_pi
  intro i
  let a (p : ℝ×ℝ) := -239/500-(227/250)*p.2+(3277/1000)*p.1
  let b (p : ℝ×ℝ) := 213/500+(713/500)*p.2-(3237/1000)*p.1
  fin_cases i
  · change Continuous a
    dsimp [a]
    fun_prop
  · change Continuous b
    dsimp [b]
    fun_prop
  · change Continuous (fun p => 1-a p-b p)
    dsimp [a,b]
    fun_prop

theorem hasDerivAt_seamWingBeta {h τ : ℝ → ℝ} {dh dt s : ℝ}
    (hh : HasDerivAt h dh s) (ht : HasDerivAt τ dt s) (i : Fin 3) :
    HasDerivAt (fun v => seamWingBeta (h v) (τ v) i) (seamWingBetaSlope dh dt i) s := by
  have A := ((ht.const_mul (-(227/250))).add (hh.const_mul (3277/1000))).const_add (-239/500)
  have B := ((ht.const_mul (713/500)).sub (hh.const_mul (3237/1000))).const_add (213/500)
  have A' : HasDerivAt (fun v => -239/500-(227/250)*τ v+(3277/1000)*h v)
      (-(227/250)*dt+(3277/1000)*dh) s := by
    convert A using 1 <;> first | rfl | (funext x; simp [Pi.add_apply]; ring)
  have B' : HasDerivAt (fun v => 213/500+(713/500)*τ v-(3237/1000)*h v)
      ((713/500)*dt-(3237/1000)*dh) s := by
    convert B using 1 <;> first | rfl | (funext x; simp [Pi.sub_apply]; ring)
  fin_cases i
  · exact A'
  · exact B'
  · exact (A'.const_sub 1).sub B'

theorem hasDerivAt_seamFaceRatios {h τ : ℝ → ℝ} {dh dt s : ℝ}
    (hh : HasDerivAt h dh s) (ht : HasDerivAt τ dt s) (i : Fin 3) :
    HasDerivAt (fun v => seamFaceRatios (h v) (τ v) i) (seamFaceRatiosSlope dh dt i) s := by
  fin_cases i
  · exact hh.const_sub 1
  · exact ht.const_sub 1
  · exact ht

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def seamWingSkewX (h τ z : ℝ) : ℝ := 1-h+(1-τ)*z
def seamWingSkewY (h τ z : ℝ) : ℝ := 1-h-τ*z

noncomputable def seamWingSkewMargin (q h τ z : ℝ) : ℝ :=
  let x := max 0 (seamWingSkewX h τ z)
  let y := max 0 (seamWingSkewY h τ z)
  let β := seamWingBeta h τ
  β 0+β 1*y^(variationP q)+β 2*x^(variationP q)-moment q (x^(variationR q)+y^(variationR q)-1)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold.SeamWingIntervals
open Set
def validDomain (v : Fin 3 → ℝ) : Prop :=
  v 0≤v 1 ∧ (87/1250)*(2-v 0)≤v 1 ∧
    ¬(6/53<v 0 ∧ (1/10)*(2-v 0)<v 1) ∧
    0≤seamWingSkewX (v 0) (v 1) (v 2) ∧ 0≤seamWingSkewY (v 0) (v 1) (v 2)
end HlawkaSchatten.Threshold.SeamWingIntervals
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6500000

def seamWingParameters (h τ : ℝ) : Prop :=
  h∈Icc (3/50:ℝ) (2/11) ∧ τ∈Icc (13/100:ℝ) (1/2) ∧ h≤τ ∧
    (87/1250)*(2-h)≤τ ∧ ¬(6/53<h ∧ (1/10)*(2-h)<τ)

def seamWingChart (i : Fin 3) : Prop :=
  ∀ h τ : ℝ, seamWingParameters h τ → ∀ t∈Icc (0:ℝ) 1,
    0<faceChartMargin criticalQ (seamWingBeta h τ) i (seamFaceRatios h τ) t

def seamWingRegion : Set (Fin 3 → ℝ) :=
  seamFaceRegion (9/20) (47/97) ∩ {u | ¬(u 0<47/100 ∧ 1/10<u 2)}

private theorem seamWingRegion_compact : IsCompact seamWingRegion := by
  apply (seamFaceRegion_compact _ _).inter_right
  exact (isOpen_lt (continuous_apply 0) continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply 2)) |>.isClosed_compl

private noncomputable def seamWingGlobalBeta (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  seamWingBeta (seamFaceDepth u) (seamFaceSkew u)

private theorem seamWingGlobalBeta_continuous : Continuous seamWingGlobalBeta := by
  have hden : Continuous (fun u : Fin 3 → ℝ => max (1/4) (1-u 0)) := by fun_prop
  have hden₀ (u : Fin 3 → ℝ) : max (1/4) (1-u 0)≠0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_left _ _)).ne'
  have h0 : Continuous seamFaceDepth := continuous_const.sub ((continuous_apply 0).div hden hden₀)
  have hτ : Continuous seamFaceSkew := (continuous_apply 2).div hden hden₀
  exact seamWingBeta_continuous.comp (h0.prodMk hτ)

private theorem seamWing_normalize {u : Fin 3 → ℝ} (hu : u∈seamWingRegion) :
    seamWingParameters (seamFaceDepth u) (seamFaceSkew u) ∧
      seamFaceRatios (seamFaceDepth u) (seamFaceSkew u)=(fun j => u j/(1-u 0)) := by
  obtain ⟨⟨hs,h21,h10,hmin,hlo,hhi⟩,hOutside⟩ := hu
  rw [Fin.sum_univ_three] at hs
  let m := 1-u 0
  let h := seamFaceDepth u
  let τ := seamFaceSkew u
  have hm : 0<m := by dsimp [m]; linarith only [hhi]
  have hM : max (1/4) (1-u 0)=m := max_eq_right (by linarith only [hhi])
  have hhEq : h=1-u 0/m := by unfold h seamFaceDepth; rw [hM]
  have hτEq : τ=u 2/m := by unfold τ seamFaceSkew; rw [hM]
  have hh : h∈Icc (3/50:ℝ) (2/11) := by
    rw [hhEq]
    have H := (le_div_iff₀ hm).mpr (show (9/11)*m≤u 0 by dsimp [m]; linarith only [hlo])
    have J := (div_le_iff₀ hm).mpr (show u 0≤(47/50)*m by dsimp [m]; linarith only [hhi])
    exact ⟨by linarith only [J],by linarith only [H]⟩
  have hTauDepth : h≤τ := by
    rw [hhEq,hτEq,le_div_iff₀ hm]
    have H : (1-u 0/m)*m=m-u 0 := by
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hm.ne']
    rw [H]
    dsimp [m]
    linarith only [hs,h10]
  have hmEq : (2-h)*m=1 := by
    rw [hhEq,show 2-(1-u 0/m)=1+u 0/m by ring,add_mul,one_mul,div_mul_cancel₀ _ hm.ne']
    dsimp [m]
    ring
  have hTauLow : (87/1250)*(2-h)≤τ := by
    rw [hτEq,le_div_iff₀ hm,mul_assoc,hmEq,mul_one]
    exact hmin
  have hτ : τ∈Icc (13/100:ℝ) (1/2) := by
    refine ⟨by linarith only [hTauLow,hTauDepth],?_⟩
    rw [hτEq,div_le_iff₀ hm]
    dsimp [m]
    linarith only [hs,h21]
  have hReg : ¬(6/53<h ∧ (1/10)*(2-h)<τ) := by
    intro H
    apply hOutside
    have hl := H.1
    rw [hhEq,lt_sub_iff_add_lt,show (6/53:ℝ)+u 0/m<1 ↔ u 0/m<47/53 by constructor <;> intro K <;> linarith only [K],
      div_lt_iff₀ hm] at hl
    have hr := H.2
    rw [hτEq,lt_div_iff₀ hm,mul_assoc,hmEq,mul_one] at hr
    exact ⟨by dsimp [m] at hl; linarith only [hl],hr⟩
  refine ⟨⟨hh,hτ,hTauDepth,hTauLow,hReg⟩,?_⟩
  funext j
  fin_cases j
  · change 1-h=u 0/m
    rw [hhEq]
    ring
  · change 1-τ=u 1/m
    rw [hτEq]
    apply (eq_div_iff hm.ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hm.ne']
    dsimp [m]
    linarith only [hs]
  · exact hτEq

theorem critical_affine_wing_zero_shell (charts : ∀ i, seamWingChart i) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0≤w 3 → w 3≤δ →
      w 2≤w 1 → w 1≤w 0 → 9/20≤w 0/(1-w 3) → w 0/(1-w 3)≤47/97 →
      87/1250≤w 2/(1-w 3) → ¬seamRegularRegion w → ScalarBudget criticalQ w 1 := by
  have hq₁ : 1<criticalQ :=
    (by norm_num : (1:ℝ)<((780239/492276:ℚ):ℝ)).trans_le criticalQ_tight_rational_bounds.1
  have hChart (u : Fin 3 → ℝ) (hu : u∈seamWingRegion) (i : Fin 3) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      0<faceChartMargin criticalQ (seamWingGlobalBeta u) i u t := by
    obtain ⟨hP,hR⟩ := seamWing_normalize hu
    have hp := seamFaceRegion_positive hu.1
    have hm : 0<1-u 0 := by linarith only [hu.1.2.2.2.2.2]
    have H := charts i (seamFaceDepth u) (seamFaceSkew u) hP t ht
    rw [hR] at H
    unfold faceChartMargin firstVariationU firstVariationV at H ⊢
    have e (a b : Fin 3) (s : ℝ) : s*(u a/(1-u 0))/(u b/(1-u 0))=s*u a/u b := by
      field_simp [hm.ne',(hp b).ne']
    simp only [e] at H
    exact H
  obtain ⟨δ,hδ,hδ₁,H⟩ := seam_face_shell_of_charts hq₁ seamWingRegion_compact
    (fun u hu => ⟨hu.1.1,seamFaceRegion_positive hu.1⟩) seamWingGlobalBeta_continuous
    (fun u _ => (seamWingBeta_sum _ _).le) hChart
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro w hs hr hrδ h21 h10 hlo hhi hmin hn
  let u : Fin 3 → ℝ := fun i => w i.castSucc/(1-w 3)
  have hm : 0<1-w 3 := by linarith only [hrδ,hδ₁]
  have hS : ∑ i,u i=1 := by
    rw [Fin.sum_univ_three]
    change w 0/(1-w 3)+w 1/(1-w 3)+w 2/(1-w 3)=1
    rw [←add_div,←add_div]
    apply (div_eq_iff hm.ne').mpr
    rw [Fin.sum_univ_four] at hs
    linarith only [hs]
  exact H w hr hrδ ⟨⟨hS,div_le_div_of_nonneg_right h21 hm.le,
    div_le_div_of_nonneg_right h10 hm.le,hmin,hlo,hhi⟩,
    fun h => hn ⟨h.2.le,h.1.le⟩⟩


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem seamWingChart_zero_of_skew
    (skew : ∀ h τ z : ℝ, seamWingParameters h τ → z∈Icc (-2:ℝ) 8 →
      SeamWingIntervals.validDomain ![h,τ,z] → 0<seamWingSkewMargin criticalQ h τ z) : seamWingChart 0 := by
  intro h τ hP t ht
  obtain ⟨hh,hτ,hSort,hSmall,hRegular⟩ := hP
  let a := (1-t)*(1-h)/τ
  let b := t*(1-h)/(1-τ)
  let z := a-b
  have hτ₀ : 0<τ := by linarith only [hτ.1]
  have hτ₁ : 0<1-τ := by linarith only [hτ.2]
  have hh₀ : 0≤1-h := by linarith only [hh.2]
  have ha : 0≤a := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hh₀) hτ₀.le
  have hb : 0≤b := div_nonneg (mul_nonneg ht.1 hh₀) hτ₁.le
  have hk : τ*a+(1-τ)*b=1-h := by
    dsimp [a,b]
    field_simp [hτ₀.ne',hτ₁.ne'] <;> ring
  have hb₂ : b≤2 := by
    have H := mul_le_mul_of_nonneg_right ht.2 hh₀
    exact (div_le_iff₀ hτ₁).mpr (by linarith only [H,hh.1,hτ.2])
  have ha₈ : a≤8 := by
    have H := mul_le_mul_of_nonneg_right (show 1-t≤1 by linarith only [ht.1]) hh₀
    exact (div_le_iff₀ hτ₀).mpr (by linarith only [H,hh.1,hτ.1])
  have hz : z∈Icc (-2:ℝ) 8 := by dsimp [z]; exact ⟨by linarith only [ha,hb₂],by linarith only [hb,ha₈]⟩
  have hA : seamWingSkewX h τ z=a := by dsimp [seamWingSkewX,z]; nlinarith only [hk]
  have hB : seamWingSkewY h τ z=b := by dsimp [seamWingSkewY,z]; nlinarith only [hk]
  have hD : SeamWingIntervals.validDomain ![h,τ,z] := by
    change h≤τ ∧ (87/1250)*(2-h)≤τ ∧ ¬(6/53<h ∧ (1/10)*(2-h)<τ) ∧
      0≤seamWingSkewX h τ z ∧ 0≤seamWingSkewY h τ z
    exact ⟨hSort,hSmall,hRegular,hA.symm ▸ ha,hB.symm ▸ hb⟩
  have H := skew h τ z ⟨hh,hτ,hSort,hSmall,hRegular⟩ hz hD
  unfold seamWingSkewMargin at H
  simp only [hA,hB,max_eq_right ha,max_eq_right hb] at H
  change 0<seamWingBeta h τ 0+seamWingBeta h τ 1*b^(variationP criticalQ)+
    seamWingBeta h τ 2*a^(variationP criticalQ)-moment criticalQ (b^(variationR criticalQ)+a^(variationR criticalQ)-1)
  rw [add_comm (b^(variationR criticalQ))]
  exact H


end HlawkaSchatten.Threshold
end

namespace HlawkaSchatten.Threshold
open Set
deriving instance DecidableEq for RatInterval

private def wingCover0_Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(-2:ℚ),(8:ℚ)⟩]

private def wingCover0_0Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(-2:ℚ),(3:ℚ)⟩]

private def wingCover0_00Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(-2:ℚ),(1/2:ℚ)⟩]

private def wingCover0_000Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(-2:ℚ),(-3/4:ℚ)⟩]

private def wingCover0_0000Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(63/200:ℚ)⟩, ⟨(-2:ℚ),(-3/4:ℚ)⟩]

private theorem wingCover0_0000 {v : Fin 3 → ℝ} (hv : wingCover0_0000Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover0_0000Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_0_group_2 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private def wingCover0_0001Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(63/200:ℚ),(1/2:ℚ)⟩, ⟨(-2:ℚ),(-3/4:ℚ)⟩]

private theorem wingCover0_0001 {v : Fin 3 → ℝ} (hv : wingCover0_0001Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover0_0001Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact (HlawkaSchatten.LpThreshold.critical_affine_wing_chart_0_group_3).1 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingCover0_000 {v : Fin 3 → ℝ} (hv : wingCover0_000Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover0_000Box) hv 1
  cases side
  · have eq : wingCover0_0000Box=wingCover0_000Box.split 1 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_0000 (show wingCover0_0000Box.Contains v by rwa [eq]) hD
  · have eq : wingCover0_0001Box=wingCover0_000Box.split 1 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_0001 (show wingCover0_0001Box.Contains v by rwa [eq]) hD

private def wingCover0_001Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(-3/4:ℚ),(1/2:ℚ)⟩]

private def wingCover0_0010Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(-3/4:ℚ),(-1/8:ℚ)⟩]

private def wingCover0_00100Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(63/200:ℚ)⟩, ⟨(-3/4:ℚ),(-1/8:ℚ)⟩]

private def wingCover0_001000Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(63/200:ℚ)⟩, ⟨(-3/4:ℚ),(-7/16:ℚ)⟩]

private theorem wingCover0_001000 {v : Fin 3 → ℝ} (hv : wingCover0_001000Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover0_001000Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_0_group_4 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private def wingCover0_001001Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(63/200:ℚ)⟩, ⟨(-7/16:ℚ),(-1/8:ℚ)⟩]

private theorem wingCover0_001001 {v : Fin 3 → ℝ} (hv : wingCover0_001001Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover0_001001Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact (HlawkaSchatten.LpThreshold.critical_affine_wing_chart_0_group_5).1 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingCover0_00100 {v : Fin 3 → ℝ} (hv : wingCover0_00100Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover0_00100Box) hv 2
  cases side
  · have eq : wingCover0_001000Box=wingCover0_00100Box.split 2 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_001000 (show wingCover0_001000Box.Contains v by rwa [eq]) hD
  · have eq : wingCover0_001001Box=wingCover0_00100Box.split 2 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_001001 (show wingCover0_001001Box.Contains v by rwa [eq]) hD

private def wingCover0_00101Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(63/200:ℚ),(1/2:ℚ)⟩, ⟨(-3/4:ℚ),(-1/8:ℚ)⟩]

private theorem wingCover0_00101 {v : Fin 3 → ℝ} (hv : wingCover0_00101Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover0_00101Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact (HlawkaSchatten.LpThreshold.critical_affine_wing_chart_0_group_5).2 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingCover0_0010 {v : Fin 3 → ℝ} (hv : wingCover0_0010Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover0_0010Box) hv 1
  cases side
  · have eq : wingCover0_00100Box=wingCover0_0010Box.split 1 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_00100 (show wingCover0_00100Box.Contains v by rwa [eq]) hD
  · have eq : wingCover0_00101Box=wingCover0_0010Box.split 1 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_00101 (show wingCover0_00101Box.Contains v by rwa [eq]) hD

private def wingCover0_0011Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(-1/8:ℚ),(1/2:ℚ)⟩]

private theorem wingCover0_0011 {v : Fin 3 → ℝ} (hv : wingCover0_0011Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover0_0011Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_0_group_1 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingCover0_001 {v : Fin 3 → ℝ} (hv : wingCover0_001Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover0_001Box) hv 2
  cases side
  · have eq : wingCover0_0010Box=wingCover0_001Box.split 2 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_0010 (show wingCover0_0010Box.Contains v by rwa [eq]) hD
  · have eq : wingCover0_0011Box=wingCover0_001Box.split 2 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_0011 (show wingCover0_0011Box.Contains v by rwa [eq]) hD

private theorem wingCover0_00 {v : Fin 3 → ℝ} (hv : wingCover0_00Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover0_00Box) hv 2
  cases side
  · have eq : wingCover0_000Box=wingCover0_00Box.split 2 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_000 (show wingCover0_000Box.Contains v by rwa [eq]) hD
  · have eq : wingCover0_001Box=wingCover0_00Box.split 2 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_001 (show wingCover0_001Box.Contains v by rwa [eq]) hD

private def wingCover0_01Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(1/2:ℚ),(3:ℚ)⟩]

private theorem wingCover0_01 {v : Fin 3 → ℝ} (hv : wingCover0_01Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover0_01Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_0_group_0 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingCover0_0 {v : Fin 3 → ℝ} (hv : wingCover0_0Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover0_0Box) hv 2
  cases side
  · have eq : wingCover0_00Box=wingCover0_0Box.split 2 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_00 (show wingCover0_00Box.Contains v by rwa [eq]) hD
  · have eq : wingCover0_01Box=wingCover0_0Box.split 2 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_01 (show wingCover0_01Box.Contains v by rwa [eq]) hD

private def wingCover0_1Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(3:ℚ),(8:ℚ)⟩]

private theorem wingCover0_1 {v : Fin 3 → ℝ} (hv : wingCover0_1Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover0_1Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact (HlawkaSchatten.LpThreshold.critical_affine_wing_chart_0_group_3).2 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingCover0_ {v : Fin 3 → ℝ} (hv : wingCover0_Box.Contains v) (hD : SeamWingIntervals.validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover0_Box) hv 2
  cases side
  · have eq : wingCover0_0Box=wingCover0_Box.split 2 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_0 (show wingCover0_0Box.Contains v by rwa [eq]) hD
  · have eq : wingCover0_1Box=wingCover0_Box.split 2 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover0_1 (show wingCover0_1Box.Contains v by rwa [eq]) hD

private theorem wingChart0 : seamWingChart 0 := by
  apply seamWingChart_zero_of_skew
  intro h τ t hP ht hD
  have hv : wingCover0_Box.Contains ![h,τ,t] := by
    intro j
    fin_cases j <;> norm_num [wingCover0_Box,RatInterval.Contains,Matrix.cons_val_two]
    · exact hP.1
    · exact hP.2.1
    · exact ht
  exact wingCover0_ hv hD

private def wingCover1_Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩]

private def wingCover1_0Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(63/200:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩]

private def wingCover1_00Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(89/400:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩]

private def wingCover1_000Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(89/400:ℚ)⟩, ⟨(0:ℚ),(1/2:ℚ)⟩]

private theorem wingCover1_000 {v : Fin 3 → ℝ} (hv : wingCover1_000Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 1 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover1_000Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_1_group_1 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private def wingCover1_001Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(89/400:ℚ)⟩, ⟨(1/2:ℚ),(1:ℚ)⟩]

private def wingCover1_0010Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(89/400:ℚ)⟩, ⟨(1/2:ℚ),(3/4:ℚ)⟩]

private theorem wingCover1_0010 {v : Fin 3 → ℝ} (hv : wingCover1_0010Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 1 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover1_0010Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact (HlawkaSchatten.LpThreshold.critical_affine_wing_chart_1_group_2).1 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private def wingCover1_0011Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(89/400:ℚ)⟩, ⟨(3/4:ℚ),(1:ℚ)⟩]

private theorem wingCover1_0011 {v : Fin 3 → ℝ} (hv : wingCover1_0011Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 1 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover1_0011Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_1_group_0 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingCover1_001 {v : Fin 3 → ℝ} (hv : wingCover1_001Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 1 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover1_001Box) hv 2
  cases side
  · have eq : wingCover1_0010Box=wingCover1_001Box.split 2 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover1_0010 (show wingCover1_0010Box.Contains v by rwa [eq]) hD
  · have eq : wingCover1_0011Box=wingCover1_001Box.split 2 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover1_0011 (show wingCover1_0011Box.Contains v by rwa [eq]) hD

private theorem wingCover1_00 {v : Fin 3 → ℝ} (hv : wingCover1_00Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 1 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover1_00Box) hv 2
  cases side
  · have eq : wingCover1_000Box=wingCover1_00Box.split 2 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover1_000 (show wingCover1_000Box.Contains v by rwa [eq]) hD
  · have eq : wingCover1_001Box=wingCover1_00Box.split 2 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover1_001 (show wingCover1_001Box.Contains v by rwa [eq]) hD

private def wingCover1_01Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(89/400:ℚ),(63/200:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩]

private theorem wingCover1_01 {v : Fin 3 → ℝ} (hv : wingCover1_01Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 1 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover1_01Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact (HlawkaSchatten.LpThreshold.critical_affine_wing_chart_1_group_2).2.1 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingCover1_0 {v : Fin 3 → ℝ} (hv : wingCover1_0Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 1 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover1_0Box) hv 1
  cases side
  · have eq : wingCover1_00Box=wingCover1_0Box.split 1 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover1_00 (show wingCover1_00Box.Contains v by rwa [eq]) hD
  · have eq : wingCover1_01Box=wingCover1_0Box.split 1 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover1_01 (show wingCover1_01Box.Contains v by rwa [eq]) hD

private def wingCover1_1Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(63/200:ℚ),(1/2:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩]

private theorem wingCover1_1 {v : Fin 3 → ℝ} (hv : wingCover1_1Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 1 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover1_1Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact (HlawkaSchatten.LpThreshold.critical_affine_wing_chart_1_group_2).2.2 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingCover1_ {v : Fin 3 → ℝ} (hv : wingCover1_Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 1 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  obtain ⟨side,hs⟩ := FaceBox.split_covers (b:=wingCover1_Box) hv 1
  cases side
  · have eq : wingCover1_0Box=wingCover1_Box.split 1 false := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover1_0 (show wingCover1_0Box.Contains v by rwa [eq]) hD
  · have eq : wingCover1_1Box=wingCover1_Box.split 1 true := by
      funext i
      fin_cases i <;> decide +kernel
    exact wingCover1_1 (show wingCover1_1Box.Contains v by rwa [eq]) hD

private theorem wingChart1 : seamWingChart 1 := by
  intro h τ hP t ht
  have hv : wingCover1_Box.Contains ![h,τ,t] := by
    intro j
    fin_cases j <;> norm_num [wingCover1_Box,RatInterval.Contains,Matrix.cons_val_two]
    · exact hP.1
    · exact hP.2.1
    · exact ht
  exact wingCover1_ hv hP

private def wingCover2_Box : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(1/2:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩]

private theorem wingCover2_ {v : Fin 3 → ℝ} (hv : wingCover2_Box.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<faceChartMargin criticalQ (seamWingBeta (v 0) (v 1)) 2 (seamFaceRatios (v 0) (v 1)) (v 2) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  norm_num [wingCover2_Box,RatInterval.Contains,Matrix.cons_val_two] at h0 h1 h2
  exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0 (v 0) (v 1) (v 2) (by linarith only [h0.1]) (by linarith only [h0.2]) (by linarith only [h1.1]) (by linarith only [h1.2]) (by linarith only [h2.1]) (by linarith only [h2.2]) hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2

private theorem wingChart2 : seamWingChart 2 := by
  intro h τ hP t ht
  have hv : wingCover2_Box.Contains ![h,τ,t] := by
    intro j
    fin_cases j <;> norm_num [wingCover2_Box,RatInterval.Contains,Matrix.cons_val_two]
    · exact hP.1
    · exact hP.2.1
    · exact ht
  exact wingCover2_ hv hP
end HlawkaSchatten.Threshold

open HlawkaSchatten.Threshold

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    ∃ d : ℝ, 0<d ∧ d≤1/4 ∧ ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0≤w 3 → w 3≤d →
      w 2≤w 1 → w 1≤w 0 → 9/20≤w 0/(1-w 3) → w 0/(1-w 3)≤47/97 →
      87/1250≤w 2/(1-w 3) → ¬(1/10≤w 2/(1-w 3) ∧ w 0/(1-w 3)≤47/100) → B w := by
  have charts (i : Fin 3) : seamWingChart i := by
    fin_cases i
    · exact wingChart0
    · exact wingChart1
    · exact wingChart2
  simpa only [ScalarBudget,signCenters,moment,criticalQ,seamRegularRegion] using
    critical_affine_wing_zero_shell charts

#print axioms solution
