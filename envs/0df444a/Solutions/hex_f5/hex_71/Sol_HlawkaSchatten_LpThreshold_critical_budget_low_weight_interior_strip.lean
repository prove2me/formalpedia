-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T17:59:34.154277+00:00
-- url     : https://prove2.me/submissions/4e30257a-8a15-4b5a-9de2-10bf5f231f33

import Theorems.hex_7c.hex_c6.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_0
import Theorems.hex_a4.hex_61.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_1
import Theorems.hex_46.hex_45.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_2
import Theorems.hex_f6.hex_79.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_3
import Theorems.hex_52.hex_df.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_4
import Theorems.hex_92.hex_66.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_5
import Theorems.hex_91.hex_5a.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_6
import Theorems.hex_ce.hex_8d.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_7
import Theorems.hex_9f.hex_f6.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_8
import Theorems.hex_ab.hex_16.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_9
import Theorems.hex_e1.hex_1c.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_10
import Theorems.hex_cf.hex_30.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_11
import Theorems.hex_04.hex_25.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_12
import Theorems.hex_12.hex_9f.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_13
import Theorems.hex_9e.hex_46.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_14
import Theorems.hex_5f.hex_af.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_15
import Theorems.hex_6b.hex_40.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_16
import Theorems.hex_39.hex_55.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_17
import Theorems.hex_e2.hex_0e.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_18
import Theorems.hex_9b.hex_9b.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_19
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 45000000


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

structure RayProfile where
  weights : Fin 4 → ℚ
  coefficients : Fin 3 → ℚ

def RayProfile.signed (p : RayProfile) : Fin (4+3) → ℚ :=
  Fin.addCases p.weights (fun j => -p.coefficients j)

structure RayTrial where
  center : ℚ
  horizontal : ℚ
  vertical : ℚ

def rayMeasurements {R : Type*} [Field R] (x : Fin 3 → R) (h : R) : Fin (4+3) → R :=
  Fin.addCases (fun i => (signCenters (x 0) (x 1) (x 2) i-h)/2) x

private def horizontalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,1,0],![1,0,0],![1,0,0]] main
private def verticalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,0,1],![0,0,1],![0,1,0]] main

def RayTrial.midpoints (t : RayTrial) (r : RayRectangle) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (rayPoint main r.horizontal.midpoint r.vertical.midpoint) t.center
def RayTrial.first (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (horizontalRay main) t.horizontal
def RayTrial.second (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (verticalRay main) t.vertical

def RayTrial.translation (t : RayTrial) (r : RayRectangle) (x y : ℝ) : ℝ :=
  (t.center:ℝ)+(t.horizontal:ℝ)*(x-r.horizontal.midpoint)+
    (t.vertical:ℝ)*(y-r.vertical.midpoint)

private theorem measurements_affine (t : RayTrial) (r : RayRectangle) (main : Fin 3) (x y : ℝ)
    (i : Fin (4+3)) :
    rayMeasurements (rayPoint main x y) (t.translation r x y) i =
      (t.midpoints r main i:ℝ)+(t.first main i:ℝ)*(x-r.horizontal.midpoint)+
        (t.second main i:ℝ)*(y-r.vertical.midpoint) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_left,RayTrial.translation]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,signCenters,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_right]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,
      Matrix.cons_val_two]

structure RayLeaf where
  trial : RayTrial
  powers : Fin (4+3) → PowerRowCertificate

def RayLeaf.Valid (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Prop :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (∀ i,(leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Decidable (leaf.Valid r main lo hi profiles) := by
  unfold RayLeaf.Valid
  infer_instance

def RayLeaf.check (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Bool :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (List.finRange (4+3)).all (fun i =>
    decide ((leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)) &&
    profiles.all (fun p => decide (affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0))

private theorem RayLeaf.valid_of_check {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : leaf.check r main lo hi profiles=true) :
    leaf.Valid r main lo hi profiles := by
  simp only [RayLeaf.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i => H.1 i (List.mem_finRange i),List.forall_iff_forall_mem.mpr H.2⟩

private theorem RayLeaf.sound {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3}
    {lo hi : ℚ} {profiles : List RayProfile} {q x y : ℝ}
    (H : leaf.Valid r main lo hi profiles) (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) (leaf.trial.translation r x y)) := by
  rw [List.forall_iff_forall_mem] at ⊢
  intro p hp
  obtain ⟨valid,check⟩ := H
  have bound := (List.forall_iff_forall_mem.mp check) p hp
  have Hr := affinePowerSum_nonpos_of_certificate p.signed (leaf.trial.midpoints r main)
    (leaf.trial.first main) (leaf.trial.second main) leaf.powers hlo hl hh valid bound
    (RatInterval.centered hx) (RatInterval.centered hy)
  unfold affinePowerSum at Hr
  simp_rw [←measurements_affine] at Hr
  rw [Fin.sum_univ_add] at Hr
  simp only [RayProfile.signed,rayMeasurements,Fin.addCases_left,Fin.addCases_right,
    Rat.cast_neg,neg_mul,Finset.sum_neg_distrib] at Hr
  exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg] using Hr)

inductive RayTree where
  | leaf (data : RayLeaf)
  | split (axis : Bool) (lower upper : RayTree)

def RayTree.Valid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Prop
  | .leaf data => data.Valid r main lo hi profiles
  | .split axis lower upper =>
    lower.Valid (r.half axis false) main lo hi profiles ∧ upper.Valid (r.half axis true) main lo hi profiles

instance RayTree.validDecidable (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) (tree : RayTree) :
    Decidable (tree.Valid r main lo hi profiles) :=
  match tree with
  | .leaf data => inferInstanceAs (Decidable (data.Valid r main lo hi profiles))
  | .split axis lower upper =>
    @instDecidableAnd _ _ (RayTree.validDecidable (r.half axis false) main lo hi profiles lower)
      (RayTree.validDecidable (r.half axis true) main lo hi profiles upper)

def RayTree.check (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Bool
  | .leaf data => data.check r main lo hi profiles
  | .split axis lower upper =>
    lower.check (r.half axis false) main lo hi profiles && upper.check (r.half axis true) main lo hi profiles

theorem RayTree.valid_of_check {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : tree.check r main lo hi profiles=true) :
    tree.Valid r main lo hi profiles := by
  induction tree generalizing r with
  | leaf data => exact RayLeaf.valid_of_check H
  | split axis lower upper left right =>
    rw [RayTree.check,Bool.and_eq_true] at H
    exact ⟨left H.1,right H.2⟩

theorem RayTree.sound {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} {q x y : ℝ} (H : tree.Valid r main lo hi profiles)
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) h) := by
  induction tree generalizing r with
  | leaf data => exact ⟨_,RayLeaf.sound H hlo hl hh hx hy⟩
  | split axis lower upper left right =>
    obtain ⟨side,hs,ht⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 hs ht
    · exact right H.2 hs ht

theorem RayTree.critical_root {tree : RayTree} {main : Fin 3}
    {profiles : List RayProfile} {x y : ℝ}
    (H : tree.Valid RayRectangle.root main (39624/25000) (396241/250000) profiles)
    (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, profiles.Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) :=
  RayTree.sound H (by norm_num) criticalQ_rational_bounds.1 criticalQ_rational_bounds.2
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hx))
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hy))

theorem scalarBudget_of_profile_mix {n : ℕ} {q cap : ℝ} (hq : 0<q)
    (p : Fin n → RayProfile) (μ : Fin n → ℝ) (hμ : ∀ i,0≤μ i)
    (hSum : ∑ i,μ i=1)
    (ha : ∀ i j,0≤(p i).coefficients j)
    (hs : ∀ i,∑ j,((p i).coefficients j:ℝ)≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h,(List.ofFn p).Forall (fun profile =>
        RayBudget q (fun i => (profile.weights i:ℝ)) (fun j => (profile.coefficients j:ℝ))
          (rayPoint main x y) h)) :
    ScalarBudget q (fun j => ∑ i,μ i*((p i).weights j:ℝ)) cap := by
  let a := fun (j : Fin 3) => ∑ i,μ i*((p i).coefficients j:ℝ)
  apply scalarBudget_of_charts (a:=a) hq
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by exact_mod_cast ha i j)
  · unfold a
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i,μ i*cap := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hμ i)
      _ = cap := by rw [← Finset.sum_mul,hSum,one_mul]
  · intro main x y hx hy
    obtain ⟨h,H⟩ := charts main x y hx hy
    refine ⟨h,?_⟩
    have ht (i : Fin n) := (List.forall_iff_forall_mem.mp H) (p i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    unfold RayBudget a at *
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun j i =>
      μ i*((p i).coefficients j:ℝ)*moment q (rayPoint main x y j))]
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hμ i)

end HlawkaSchatten.Threshold
end

section
open Set Filter
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def sortedWeightBox {n : ℕ} (lo hi : Fin n → ℝ) (mass : ℝ) : Set (Fin n → ℝ) :=
  {w | (∑ i,w i)=mass ∧ (∀ i,lo i≤w i ∧ w i≤hi i) ∧ Antitone w}

def isPinnedWeightValue {n : ℕ} (lo hi w : Fin n → ℝ) (value : ℝ) : Prop :=
  ∃ i, w i=value ∧ (lo i=w i ∨ w i=hi i)

theorem sortedWeightBox_convex {n : ℕ} (lo hi : Fin n → ℝ) (mass : ℝ) :
    Convex ℝ (sortedWeightBox lo hi mass) := by
  rintro x ⟨hmx,hBx,hOx⟩ y ⟨hmy,hBy,hOy⟩ a b ha hb hs
  change (∑ i,(a*x i+b*y i))=mass ∧
    (∀ i,lo i≤a*x i+b*y i ∧ a*x i+b*y i≤hi i) ∧
    Antitone (fun i => a*x i+b*y i)
  refine ⟨?_,?_,?_⟩
  · simp only [Finset.sum_add_distrib,←Finset.mul_sum,hmx,hmy,←add_mul,hs,one_mul]
  · intro i
    constructor
    · have H := add_le_add (mul_le_mul_of_nonneg_left (hBx i).1 ha)
        (mul_le_mul_of_nonneg_left (hBy i).1 hb)
      simpa only [←add_mul,hs,one_mul] using H
    · have H := add_le_add (mul_le_mul_of_nonneg_left (hBx i).2 ha)
        (mul_le_mul_of_nonneg_left (hBy i).2 hb)
      simpa only [←add_mul,hs,one_mul] using H
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (hOx hij) ha) (mul_le_mul_of_nonneg_left (hOy hij) hb)

theorem sortedWeightBox_compact {n : ℕ} (lo hi : Fin n → ℝ) (mass : ℝ) :
    IsCompact (sortedWeightBox lo hi mass) := by
  let box := Set.pi Set.univ (fun i => Icc (lo i) (hi i))
  let totals : Set (Fin n → ℝ) := {w | (∑ i,w i)=mass}
  let sorted : Set (Fin n → ℝ) := ⋂ i, ⋂ j, ⋂ (_ : i≤j), {w | w j≤w i}
  have eq : sortedWeightBox lo hi mass=totals∩box∩sorted := by
    ext w
    simp only [totals,box,sorted,sortedWeightBox,mem_ofPred_eq,mem_inter_iff,
      Set.mem_pi,mem_univ,true_implies,mem_Icc,mem_iInter,Antitone,and_assoc]
  have compactBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have closedTotals : IsClosed totals :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  have closedSorted : IsClosed sorted :=
    isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _))))
  rw [eq]
  exact compactBox.of_isClosed_subset
    ((closedTotals.inter compactBox.isClosed).inter closedSorted) (fun _ h => h.1.2)

theorem sortedWeightBox_subset_hull {n : ℕ} {lo hi : Fin n → ℝ} {mass : ℝ}
    {s : Set (Fin n → ℝ)} (hs : s.Finite)
    (hv : (sortedWeightBox lo hi mass).extremePoints ℝ ⊆ s) :
    sortedWeightBox lo hi mass⊆convexHull ℝ s := by
  rw [←closure_convexHull_extremePoints (sortedWeightBox_compact lo hi mass)
    (sortedWeightBox_convex lo hi mass)]
  exact closure_minimal (convexHull_mono hv) (hs.isClosed_convexHull ℝ)

private theorem affine_stays_le {a b d : ℝ} (h : a≤b) (hd : a=b → d=0) :
    ∀ᶠ t : ℝ in 𝓝 0,a+t*d≤b := by
  rcases h.eq_or_lt with he | hl
  · simp [hd he,he]
  · have cont : Continuous (fun t : ℝ => a+t*d) := continuous_const.add (continuous_id.mul continuous_const)
    have ev := cont.continuousAt.eventually_lt continuousAt_const
      (show a+(0:ℝ)*d<b by simpa only [zero_mul,add_zero] using hl)
    exact ev.mono (fun _ h => h.le)

private theorem sorted_weight_perturbation {n : ℕ} {lo hi w d : Fin n → ℝ} {mass : ℝ}
    (hw : w∈sortedWeightBox lo hi mass) (hd : (∑ i,d i)=0)
    (pin : ∀ i,(lo i=w i ∨ w i=hi i) → d i=0)
    (same : ∀ i j,w i=w j → d i=d j) :
    ∀ᶠ t : ℝ in 𝓝 0,(fun i => w i+t*d i)∈sortedWeightBox lo hi mass := by
  obtain ⟨hm,hBox,hOrd⟩ := hw
  have bounds : ∀ᶠ t : ℝ in 𝓝 0,∀ i,lo i≤w i+t*d i ∧ w i+t*d i≤hi i := by
    apply eventually_all.mpr
    intro i
    have l := affine_stays_le (d:=-d i) (neg_le_neg (hBox i).1)
      (fun h => by rw [pin i (Or.inl (neg_injective h).symm),neg_zero])
    have u := affine_stays_le (d:=d i) (hBox i).2 (fun h => pin i (Or.inr h))
    filter_upwards [l,u] with t hl hu
    exact ⟨by linarith only [hl],hu⟩
  have order : ∀ᶠ t : ℝ in 𝓝 0,∀ i j : Fin n,i≤j → w j+t*d j≤w i+t*d i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i≤j
    · have ev := affine_stays_le (d:=d j-d i) (sub_nonpos.mpr (hOrd h))
        (fun eq => sub_eq_zero.mpr (same j i (sub_eq_zero.mp eq)))
      filter_upwards [ev] with t hp _
      linarith only [hp]
    · exact Filter.Eventually.of_forall (fun _ bad => (h bad).elim)
  filter_upwards [bounds,order] with t hB hO
  refine ⟨?_,hB,fun i j hij => hO i j hij⟩
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hm,hd,mul_zero,add_zero]

theorem extreme_sorted_weight_has_at_most_one_free_value {n : ℕ}
    {lo hi w : Fin n → ℝ} {mass a b : ℝ}
    (hw : w∈(sortedWeightBox lo hi mass).extremePoints ℝ)
    (ha : a∈range w) (hb : b∈range w)
    (haFree : ¬isPinnedWeightValue lo hi w a) (hbFree : ¬isPinnedWeightValue lo hi w b) : a=b := by
  classical
  by_contra hab
  obtain ⟨ia,hIa⟩ := ha
  obtain ⟨ib,hIb⟩ := hb
  let A := fun i : Fin n => if w i=a then (1:ℝ) else 0
  let B := fun i : Fin n => if w i=b then (1:ℝ) else 0
  let Nₐ := ∑ i,A i
  let Nᵦ := ∑ i,B i
  let d := fun i => Nᵦ*A i-Nₐ*B i
  have hd : (∑ i,d i)=0 := by
    simp only [d,Finset.sum_sub_distrib,←Finset.mul_sum]
    change Nᵦ*Nₐ-Nₐ*Nᵦ=0
    ring
  have hNᵦ : 0<Nᵦ := by
    have H : B ib≤Nᵦ := Finset.single_le_sum
      (f:=B) (fun i _ => by simp [B]; split_ifs <;> norm_num) (Finset.mem_univ ib)
    exact zero_lt_one.trans_le (by simpa only [B,hIb,if_true] using H)
  have hiNonzero : d ia=Nᵦ := by
    simp only [d,A,B,hIa,if_true,if_neg hab,mul_one,mul_zero,sub_zero]
  have pin (i : Fin n) (h : lo i=w i ∨ w i=hi i) : d i=0 := by
    have ha' : w i≠a := fun he => haFree ⟨i,he,h⟩
    have hb' : w i≠b := fun he => hbFree ⟨i,he,h⟩
    simp [d,A,B,ha',hb']
  have same (i j : Fin n) (h : w i=w j) : d i=d j := by simp [d,A,B,h]
  have hE := sorted_weight_perturbation hw.1 hd pin same
  obtain ⟨ε,hε,hNear⟩ := Metric.mem_nhds_iff.mp hE
  let t := ε/2
  have ht : 0<t := by dsimp [t]; positivity
  have htr : t<ε := by dsimp [t]; linarith only [hε]
  have hPos : t∈Metric.ball (0:ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htr
  have hNeg : -t∈Metric.ball (0:ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htr
  let p := fun i => w i+t*d i
  let q := fun i => w i+(-t)*d i
  have hSeg : w∈openSegment ℝ p q := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    change (1/2)*(w i+t*d i)+(1/2)*(w i+(-t)*d i)=w i
    ring
  have hp : p=w := hw.2 (hNear hPos) (hNear hNeg) hSeg
  have e : w ia+t*d ia=w ia := congrFun hp ia
  rw [hiNonzero] at e
  exact (mul_pos ht hNᵦ).ne' (by linarith only [e])


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

abbrev WeightTags (n : ℕ) := Fin n → Option (Fin n × Bool)

def weightAtBound {n : ℕ} (lo hi : Fin n → ℚ) (tag : Fin n × Bool) : ℚ :=
  if tag.2 then hi tag.1 else lo tag.1

def fixedWeight {n : ℕ} (lo hi : Fin n → ℚ) (tags : WeightTags n) (i : Fin n) : ℚ :=
  ((tags i).map (weightAtBound lo hi)).getD 0

def freeWeight {n : ℕ} (tags : WeightTags n) (i : Fin n) : ℚ :=
  if (tags i).isNone then 1 else 0

def completedWeight {n : ℕ} (lo hi : Fin n → ℚ) (mass : ℚ) (tags : WeightTags n) (i : Fin n) : ℚ :=
  fixedWeight lo hi tags i + freeWeight tags i * ((mass - ∑ j,fixedWeight lo hi tags j) / ∑ j,freeWeight tags j)

def rationalSortedWeightBox {n : ℕ} (lo hi : Fin n → ℚ) (mass : ℚ) (w : Fin n → ℚ) : Prop :=
  (∑ i,w i)=mass ∧ (∀ i,lo i≤w i ∧ w i≤hi i) ∧ Antitone w

instance {n : ℕ} (lo hi : Fin n → ℚ) (mass : ℚ) (w : Fin n → ℚ) :
    Decidable (rationalSortedWeightBox lo hi mass w) := by
  unfold rationalSortedWeightBox Antitone
  infer_instance

def WeightTags.Pins {n : ℕ} (lo hi : Fin n → ℚ) (tags : WeightTags n) (w : Fin n → ℚ) : Prop :=
  ∀ i, match tags i with
    | none => True
    | some p => w p.1 = weightAtBound lo hi p

instance {n : ℕ} (lo hi : Fin n → ℚ) (tags : WeightTags n) (w : Fin n → ℚ) :
    Decidable (tags.Pins lo hi w) := by
  unfold WeightTags.Pins
  have (i : Fin n) : Decidable (match tags i with
      | none => True
      | some p => w p.1 = weightAtBound lo hi p) := by cases tags i <;> infer_instance
  infer_instance

theorem extreme_sorted_weight_rational {n : ℕ} {lo hi : Fin n → ℚ} {mass : ℚ}
    {w : Fin n → ℝ}
    (hw : w ∈ (sortedWeightBox (fun i => (lo i:ℝ)) (fun i => (hi i:ℝ)) (mass:ℝ)).extremePoints ℝ) :
    ∃ tags : WeightTags n, (fun i => (completedWeight lo hi mass tags i:ℝ)) = w ∧
      tags.Pins lo hi (completedWeight lo hi mass tags) := by
  classical
  let L (i : Fin n) : ℝ := lo i
  let U (i : Fin n) : ℝ := hi i
  let Free (i : Fin n) := ¬isPinnedWeightValue L U w (w i)
  let z : ℝ := if h : ∃ i,Free i then w (Classical.choose h) else 0
  have encode (i : Fin n) : ∃ tag : Option (Fin n × Bool),
      match tag with
      | none => w i = z
      | some p => w i = (weightAtBound lo hi p:ℝ) ∧ w p.1 = (weightAtBound lo hi p:ℝ) := by
    by_cases h : isPinnedWeightValue L U w (w i)
    · obtain ⟨j,hj,hL | hU⟩ := h
      · refine ⟨some (j,false),?_⟩
        exact ⟨hj.symm.trans hL.symm,hL.symm⟩
      · refine ⟨some (j,true),?_⟩
        exact ⟨hj.symm.trans hU,hU⟩
    · refine ⟨none, ?_⟩
      have hz : ∃ i,Free i := ⟨i,h⟩
      rw [show z=w (Classical.choose hz) by simp only [z,dif_pos hz]]
      exact extreme_sorted_weight_has_at_most_one_free_value hw ⟨i,rfl⟩ ⟨_,rfl⟩ h
        (Classical.choose_spec hz)
  choose tags hTags using encode
  let f := fixedWeight lo hi tags
  let g := freeWeight tags
  have hDec (i : Fin n) : w i = (f i:ℝ) + (g i:ℝ)*z := by
    have h := hTags i
    cases e : tags i with
    | none => simpa [f,g,fixedWeight,freeWeight,e] using h
    | some tag =>
      rw [e] at h
      simpa [f,g,fixedWeight,freeWeight,e] using h.1
  have hMass : (mass:ℝ) = ((∑ i,f i:ℚ):ℝ) + ((∑ i,g i:ℚ):ℝ)*z := by
    have h := hw.1.1
    change (∑ i,w i)=(mass:ℝ) at h
    simp_rw [hDec] at h
    rw [Finset.sum_add_distrib,←Finset.sum_mul] at h
    push_cast
    exact h.symm
  have hComplete (i : Fin n) : (completedWeight lo hi mass tags i:ℝ)=w i := by
    change ((f i + g i*((mass-∑ j,f j)/(∑ j,g j)):ℚ):ℝ)=w i
    rw [hDec i]
    push_cast
    by_cases hn : tags i = none
    · have hgi : g i=1 := by simp [g,freeWeight,hn]
      have hg (j : Fin n) : 0≤g j := by dsimp [g,freeWeight]; split_ifs <;> norm_num
      have hG : (0:ℚ)<∑ j,g j := by
        have hb := Finset.single_le_sum (f:=g) (fun j _ => hg j) (Finset.mem_univ i)
        linarith only [hb,hgi]
      have hG' : (0:ℝ)<∑ j,(g j:ℝ) := by exact_mod_cast hG
      have eq : ((mass:ℝ) - ∑ j,(f j:ℝ)) / (∑ j,(g j:ℝ)) = z := by
        push_cast at hMass
        apply (div_eq_iff hG'.ne').mpr
        linarith only [hMass]
      rw [eq]
    · have hg : g i=0 := by
        cases e : tags i with
        | none => exact (hn e).elim
        | some tag => simp [g,freeWeight,e]
      simp [hg]
  refine ⟨tags,funext hComplete,fun i => ?_⟩
  have h := hTags i
  cases e : tags i with
  | none => exact trivial
  | some tag =>
    rw [e] at h
    change completedWeight lo hi mass tags tag.1 = weightAtBound lo hi tag
    exact_mod_cast (hComplete tag.1).trans h.2

theorem sortedWeightBox_rational_subset_hull {n : ℕ} {lo hi : Fin n → ℚ} {mass : ℚ}
    (vertices : Finset (Fin n → ℚ))
    (complete : ∀ tags : WeightTags n, tags.Pins lo hi (completedWeight lo hi mass tags) →
      rationalSortedWeightBox lo hi mass (completedWeight lo hi mass tags) → completedWeight lo hi mass tags ∈ vertices) :
    sortedWeightBox (fun i => (lo i:ℝ)) (fun i => (hi i:ℝ)) (mass:ℝ) ⊆
      convexHull ℝ ((fun v : Fin n → ℚ => fun i => (v i:ℝ)) '' (vertices : Set (Fin n → ℚ))) := by
  apply sortedWeightBox_subset_hull (vertices.finite_toSet.image _)
  intro w hw
  obtain ⟨tags,ht,hp⟩ := extreme_sorted_weight_rational hw
  refine ⟨completedWeight lo hi mass tags,complete tags hp ⟨?_,?_,?_⟩,ht⟩
  · have h := hw.1.1
    rw [←ht] at h
    change (∑ i, (completedWeight lo hi mass tags i:ℝ))=(mass:ℝ) at h
    exact_mod_cast h
  · intro i
    have h := hw.1.2.1 i
    rw [←ht] at h
    change (lo i:ℝ)≤(completedWeight lo hi mass tags i:ℝ) ∧
      (completedWeight lo hi mass tags i:ℝ)≤(hi i:ℝ) at h
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  · intro i j hij
    have h := hw.1.2.2 hij
    rw [←ht] at h
    change (completedWeight lo hi mass tags j:ℝ)≤(completedWeight lo hi mass tags i:ℝ) at h
    exact_mod_cast h

theorem sortedWeightBox_profile_mix {n m : ℕ} {lo hi : Fin n → ℚ} {mass : ℚ}
    (v : Fin m → Fin n → ℚ)
    (complete : ∀ tags : WeightTags n, tags.Pins lo hi (completedWeight lo hi mass tags) →
      rationalSortedWeightBox lo hi mass (completedWeight lo hi mass tags) →
        ∃ i, v i=completedWeight lo hi mass tags)
    {w : Fin n → ℝ}
    (hw : w ∈ sortedWeightBox (fun i => (lo i:ℝ)) (fun i => (hi i:ℝ)) (mass:ℝ)) :
    ∃ μ : Fin m → ℝ, (∀ i,0≤μ i) ∧ (∑ i,μ i)=1 ∧
      ∀ j,w j=∑ i,μ i*(v i j:ℝ) := by
  classical
  let s : Finset (Fin n → ℚ) := Finset.univ.image v
  let castV (j : Fin m) (i : Fin n) : ℝ := v j i
  have hCover : ∀ tags : WeightTags n, tags.Pins lo hi (completedWeight lo hi mass tags) →
      rationalSortedWeightBox lo hi mass (completedWeight lo hi mass tags) → completedWeight lo hi mass tags ∈ s := by
    intro t h₁ h₂
    obtain ⟨j,hj⟩ := complete t h₁ h₂
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have hImage : (fun a : Fin n → ℚ => fun i => (a i:ℝ)) '' (s:Set (Fin n → ℚ)) = range castV := by
    ext a
    constructor
    · rintro ⟨u,hU,rfl⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hU
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨v j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
  have hHull := sortedWeightBox_rational_subset_hull s hCover hw
  rw [hImage,convexHull_range_eq_exists_affineCombination] at hHull
  obtain ⟨t,ν,hν,hνSum,hνMix⟩ := hHull
  rw [t.affineCombination_eq_linear_combination _ _ hνSum] at hνMix
  let μ (i : Fin m) : ℝ := if i∈t then ν i else 0
  refine ⟨μ,fun i => by dsimp [μ]; split_ifs with hi <;> simp [hν i,hi],?_,?_⟩
  · change ∑ i ∈ Finset.univ, (if i∈t then ν i else 0)=1
    rw [←Finset.sum_subset (Finset.subset_univ t) (fun j _ hj => if_neg hj)]
    simpa using hνSum
  · intro j
    have e : (∑ i ∈ t, ν i*(v i j:ℝ))=w j := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hνMix j
    rw [←e,←Finset.sum_subset (Finset.subset_univ t)
      (fun i _ hi => show μ i*(v i j:ℝ)=0 by simp [μ,hi])]
    exact Finset.sum_congr rfl (fun i hi => by simp [μ,hi])


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def boxBoundValues {n : ℕ} (lo hi : Fin n → ℚ) : Finset ℚ :=
  (Finset.univ.image lo) ∪ (Finset.univ.image hi)

def boxWeightChoices {n : ℕ} (lo hi : Fin n → ℚ) (i : Fin n) : Finset (Option ℚ) :=
  insert none (((boxBoundValues lo hi).filter (fun x => lo i≤x ∧ x≤hi i)).image some)

abbrev OptionsOnFin {n : ℕ} := ∀ i ∈ (Finset.univ : Finset (Fin n)), Option ℚ

def boxWeightPatterns {n : ℕ} (lo hi : Fin n → ℚ) : Finset (@OptionsOnFin n) :=
  Finset.univ.pi (boxWeightChoices lo hi)

def optionWeight {n : ℕ} (mass : ℚ) (t : Fin n → Option ℚ) (i : Fin n) : ℚ :=
  let free (j : Fin n) : ℚ := if (t j).isNone then 1 else 0
  let fixed (j : Fin n) : ℚ := (t j).getD 0
  fixed i + free i * ((mass-∑ j,fixed j)/(∑ j,free j))

def WeightOptionPins {n : ℕ} (lo hi : Fin n → ℚ) (t : Fin n → Option ℚ) (v : Fin n → ℚ) : Prop :=
  ∀ i, match t i with
  | none => True
  | some x => ∃ j, v j=x ∧ (lo j=x ∨ hi j=x)

instance {n : ℕ} (lo hi : Fin n → ℚ) (t : Fin n → Option ℚ) (v : Fin n → ℚ) :
    Decidable (WeightOptionPins lo hi t v) := by
  unfold WeightOptionPins
  have (i : Fin n) : Decidable (match t i with
      | none => True
      | some x => ∃ j, v j=x ∧ (lo j=x ∨ hi j=x)) := by cases t i <;> infer_instance
  infer_instance

theorem boxWeightPatterns_complete {n m : ℕ} {lo hi : Fin n → ℚ} {mass : ℚ}
    (v : Fin m → Fin n → ℚ)
    (complete : ∀ t ∈ boxWeightPatterns lo hi,
      let f := fun i => t i (Finset.mem_univ i)
      let p := optionWeight mass f
      WeightOptionPins lo hi f p → rationalSortedWeightBox lo hi mass p → ∃ j, v j=p) :
    ∀ tags : WeightTags n, tags.Pins lo hi (completedWeight lo hi mass tags) →
      rationalSortedWeightBox lo hi mass (completedWeight lo hi mass tags) →
        ∃ j, v j=completedWeight lo hi mass tags := by
  intro tags hp hBox
  let f (i : Fin n) := (tags i).map (weightAtBound lo hi)
  let t : @OptionsOnFin n := fun i _ => f i
  have hFree (i : Fin n) : (f i).isNone = (tags i).isNone := by
    cases e : tags i <;> simp [f,e]
  have hFixed (i : Fin n) : (f i).getD 0=fixedWeight lo hi tags i := rfl
  have hWeight : optionWeight mass f=completedWeight lo hi mass tags := by
    funext i
    simp only [optionWeight,completedWeight,hFree,hFixed,freeWeight]
  have hAt (i : Fin n) {tag : Fin n × Bool} (e : tags i=some tag) :
      completedWeight lo hi mass tags i = weightAtBound lo hi tag := by
    simp [completedWeight,fixedWeight,freeWeight,e]
  have hMem : t∈boxWeightPatterns lo hi := by
    apply Finset.mem_pi.mpr
    intro i hiMem
    dsimp [t,f]
    cases e : tags i with
    | none => exact Finset.mem_insert_self _ _
    | some tag =>
      have hb := hBox.2.1 i
      rw [hAt i e] at hb
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨weightAtBound lo hi tag,?_,rfl⟩)
      refine (Finset.mem_filter (p:=fun y => lo i≤y ∧ y≤hi i)).mpr ⟨?_,hb⟩
      cases h : tag.2
      · simpa only [boxBoundValues,weightAtBound,h,if_false,Bool.false_eq_true] using
          Finset.mem_union_left (Finset.univ.image hi) (Finset.mem_image_of_mem lo (Finset.mem_univ tag.1))
      · simpa only [boxBoundValues,weightAtBound,h,if_true] using
          Finset.mem_union_right (Finset.univ.image lo) (Finset.mem_image_of_mem hi (Finset.mem_univ tag.1))
  have hPins : WeightOptionPins lo hi f (completedWeight lo hi mass tags) := by
    intro i
    have h := hp i
    cases e : tags i with
    | none => simp [f,e]
    | some tag =>
      simp only [e] at h
      change completedWeight lo hi mass tags tag.1=weightAtBound lo hi tag at h
      simp only [f,e,Option.map_some]
      refine ⟨tag.1,h,?_⟩
      cases hh : tag.2 <;> simp [weightAtBound,hh]
  have h := complete t hMem (by simpa only [t,hWeight] using hPins) (by simpa only [t,hWeight] using hBox)
  simpa only [t,hWeight] using h


end HlawkaSchatten.Threshold
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 45000000


namespace HlawkaSeamLowStrip0000

def low : Fin 4 → ℚ := ![(29/100:ℚ), (0:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(11/25:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)]
def profiles : Fin 6 → RayProfile := ![
  ⟨![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)],![(10548557/40000000:ℚ), (373318083/1000000000:ℚ), (45370999/125000000:ℚ)]⟩,
  ⟨![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)],![(108216329/500000000:ℚ), (368910173/1000000000:ℚ), (414657169/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (167/600:ℚ), (23/120:ℚ), (9/100:ℚ)],![(132271109/500000000:ℚ), (13217929/40000000:ℚ), (405009557/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (203/600:ℚ), (23/120:ℚ), (3/100:ℚ)],![(27051429/125000000:ℚ), (353393501/1000000000:ℚ), (430195067/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)],![(97121831/500000000:ℚ), (7792621/20000000:ℚ), (52015661/125000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)],![(39217943/200000000:ℚ), (1450337/3906250:ℚ), (432624013/1000000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_15 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_18 x y hx hy).2.1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_7 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 6) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip0000


namespace HlawkaSeamLowStrip0001

def low : Fin 4 → ℚ := ![(29/100:ℚ), (431/1200:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(11/25:ℚ), (1/2:ℚ), (23/120:ℚ), (9/100:ℚ)]
def profiles : Fin 9 → RayProfile := ![
  ⟨![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)],![(33377373/125000000:ℚ), (368382639/1000000000:ℚ), (364598377/1000000000:ℚ)]⟩,
  ⟨![(467/1200:ℚ), (467/1200:ℚ), (23/120:ℚ), (3/100:ℚ)],![(108955331/500000000:ℚ), (48567537/125000000:ℚ), (196774521/500000000:ℚ)]⟩,
  ⟨![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)],![(3537009/20000000:ℚ), (415305303/1000000000:ℚ), (407844247/1000000000:ℚ)]⟩,
  ⟨![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)],![(54446403/250000000:ℚ), (73843917/200000000:ℚ), (412994803/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)],![(38697819/200000000:ℚ), (49289537/125000000:ℚ), (412194609/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)],![(19636093/100000000:ℚ), (75214553/200000000:ℚ), (85513261/200000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)],![(88675259/500000000:ℚ), (20482277/50000000:ℚ), (206501971/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)],![(118549897/1000000000:ℚ), (443621807/1000000000:ℚ), (54728537/125000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)],![(119125469/1000000000:ℚ), (440450597/1000000000:ℚ), (220211967/500000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_7 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_16 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_17 x y hx hy).2.1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 9) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip0001


namespace HlawkaSeamLowStrip001

def low : Fin 4 → ℚ := ![(29/100:ℚ), (0:ℚ), (23/120:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(11/25:ℚ), (1/2:ℚ), (1/2:ℚ), (9/100:ℚ)]
def profiles : Fin 8 → RayProfile := ![
  ⟨![(91/300:ℚ), (91/300:ℚ), (91/300:ℚ), (9/100:ℚ)],![(344458381/1000000000:ℚ), (16482857/50000000:ℚ), (325884479/1000000000:ℚ)]⟩,
  ⟨![(97/300:ℚ), (97/300:ℚ), (97/300:ℚ), (3/100:ℚ)],![(166808057/500000000:ℚ), (32955273/100000000:ℚ), (84207789/250000000:ℚ)]⟩,
  ⟨![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)],![(128175741/500000000:ℚ), (378337483/1000000000:ℚ), (73062207/200000000:ℚ)]⟩,
  ⟨![(467/1200:ℚ), (467/1200:ℚ), (23/120:ℚ), (3/100:ℚ)],![(43544331/200000000:ℚ), (48860387/125000000:ℚ), (391395249/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (47/200:ℚ), (47/200:ℚ), (9/100:ℚ)],![(5853741/20000000:ℚ), (292303087/1000000000:ℚ), (415009863/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)],![(283605911/1000000000:ℚ), (7288643/25000000:ℚ), (424848369/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (167/600:ℚ), (23/120:ℚ), (9/100:ℚ)],![(258752777/1000000000:ℚ), (16286061/50000000:ℚ), (415526003/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (203/600:ℚ), (23/120:ℚ), (3/100:ℚ)],![(54669113/250000000:ℚ), (176770859/500000000:ℚ), (42778183/100000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_8 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_13 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_13 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 8) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip001


namespace HlawkaSeamLowStrip010

def low : Fin 4 → ℚ := ![(11/25:ℚ), (0:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(23/50:ℚ), (137/400:ℚ), (1/2:ℚ), (9/100:ℚ)]
def profiles : Fin 8 → RayProfile := ![
  ⟨![(11/25:ℚ), (47/200:ℚ), (47/200:ℚ), (9/100:ℚ)],![(15177963/50000000:ℚ), (306550479/1000000000:ℚ), (389890261/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)],![(288091999/1000000000:ℚ), (283049199/1000000000:ℚ), (214429401/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (137/400:ℚ), (51/400:ℚ), (9/100:ℚ)],![(104759259/500000000:ℚ), (396936447/1000000000:ℚ), (78709007/200000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (137/400:ℚ), (3/16:ℚ), (3/100:ℚ)],![(212044029/1000000000:ℚ), (357698021/1000000000:ℚ), (8605159/20000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (9/40:ℚ), (9/40:ℚ), (9/100:ℚ)],![(300509239/1000000000:ℚ), (297789363/1000000000:ℚ), (200850699/500000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (51/200:ℚ), (51/200:ℚ), (3/100:ℚ)],![(69471091/250000000:ℚ), (274673237/1000000000:ℚ), (447442399/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (43/400:ℚ), (9/100:ℚ)],![(48225867/250000000:ℚ), (398036843/1000000000:ℚ), (409059689/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (67/400:ℚ), (3/100:ℚ)],![(48225867/250000000:ℚ), (44731649/125000000:ℚ), (22462167/50000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_12 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_14 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_5 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 8) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip010


namespace HlawkaSeamLowStrip0110

def low : Fin 4 → ℚ := ![(11/25:ℚ), (137/400:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(23/50:ℚ), (1/2:ℚ), (91/800:ℚ), (9/100:ℚ)]
def profiles : Fin 12 → RayProfile := ![
  ⟨![(11/25:ℚ), (57/160:ℚ), (91/800:ℚ), (9/100:ℚ)],![(100331627/500000000:ℚ), (200392243/500000000:ℚ), (19927613/50000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)],![(89121439/500000000:ℚ), (41234373/100000000:ℚ), (25588337/62500000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (333/800:ℚ), (91/800:ℚ), (3/100:ℚ)],![(142694239/1000000000:ℚ), (104800669/250000000:ℚ), (87620617/200000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)],![(23640981/200000000:ℚ), (223503357/500000000:ℚ), (434788381/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)],![(118357943/1000000000:ℚ), (440365933/1000000000:ℚ), (110319031/250000000:ℚ)]⟩,
  ⟨![(363/800:ℚ), (137/400:ℚ), (91/800:ℚ), (9/100:ℚ)],![(40043803/200000000:ℚ), (401207153/1000000000:ℚ), (49821729/125000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (43/400:ℚ), (9/100:ℚ)],![(38871747/200000000:ℚ), (161609/400000:ℚ), (80323753/200000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (91/800:ℚ), (67/800:ℚ)],![(12137367/62500000:ℚ), (201888899/500000000:ℚ), (40202433/100000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (9/25:ℚ), (9/100:ℚ), (9/100:ℚ)],![(89430953/500000000:ℚ), (204875427/500000000:ℚ), (10284681/25000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (317/800:ℚ), (91/800:ℚ), (3/100:ℚ)],![(28605757/200000000:ℚ), (409323251/1000000000:ℚ), (111911991/250000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (23/50:ℚ), (1/25:ℚ), (1/25:ℚ)],![(39795629/500000000:ℚ), (230755607/500000000:ℚ), (57362191/125000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (23/50:ℚ), (1/20:ℚ), (3/100:ℚ)],![(39795629/500000000:ℚ), (115104809/250000000:ℚ), (229994753/500000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_4 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_17 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_18 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 12) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip0110


namespace HlawkaSeamLowStrip0111

def low : Fin 4 → ℚ := ![(11/25:ℚ), (137/400:ℚ), (91/800:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(23/50:ℚ), (1/2:ℚ), (1/2:ℚ), (9/100:ℚ)]
def profiles : Fin 8 → RayProfile := ![
  ⟨![(11/25:ℚ), (137/400:ℚ), (51/400:ℚ), (9/100:ℚ)],![(42115201/200000000:ℚ), (15541599/40000000:ℚ), (20044201/50000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (137/400:ℚ), (3/16:ℚ), (3/100:ℚ)],![(107570951/500000000:ℚ), (355358041/1000000000:ℚ), (429500057/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (57/160:ℚ), (91/800:ℚ), (9/100:ℚ)],![(99593899/500000000:ℚ), (396348353/1000000000:ℚ), (404463849/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (333/800:ℚ), (91/800:ℚ), (3/100:ℚ)],![(141162521/1000000000:ℚ), (211557737/500000000:ℚ), (87144401/200000000:ℚ)]⟩,
  ⟨![(363/800:ℚ), (137/400:ℚ), (91/800:ℚ), (9/100:ℚ)],![(4017477/20000000:ℚ), (78583381/200000000:ℚ), (81241849/200000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (91/800:ℚ), (67/800:ℚ)],![(24244317/125000000:ℚ), (78919249/200000000:ℚ), (411449219/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (67/400:ℚ), (3/100:ℚ)],![(193905711/1000000000:ℚ), (178583409/500000000:ℚ), (448927471/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (317/800:ℚ), (91/800:ℚ), (3/100:ℚ)],![(70682311/500000000:ℚ), (407855367/1000000000:ℚ), (450780011/1000000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_11 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_10 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_19 x y hx hy).2.2.1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 8) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip0111


namespace HlawkaSeamLowStrip100

def low : Fin 4 → ℚ := ![(23/50:ℚ), (0:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(19/40:ℚ), (11/32:ℚ), (1/2:ℚ), (9/100:ℚ)]
def profiles : Fin 8 → RayProfile := ![
  ⟨![(23/50:ℚ), (9/40:ℚ), (9/40:ℚ), (9/100:ℚ)],![(151016479/500000000:ℚ), (74865183/250000000:ℚ), (39850631/100000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (51/200:ℚ), (51/200:ℚ), (3/100:ℚ)],![(139716971/500000000:ℚ), (275170893/1000000000:ℚ), (89079033/200000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (11/32:ℚ), (17/160:ℚ), (9/100:ℚ)],![(188386163/1000000000:ℚ), (410399251/1000000000:ℚ), (200607293/500000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (11/32:ℚ), (133/800:ℚ), (3/100:ℚ)],![(190963143/1000000000:ℚ), (360990491/1000000000:ℚ), (224023183/500000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (87/400:ℚ), (87/400:ℚ), (9/100:ℚ)],![(14944779/50000000:ℚ), (147638093/500000000:ℚ), (202914117/500000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (99/400:ℚ), (99/400:ℚ), (3/100:ℚ)],![(54316513/200000000:ℚ), (269171199/1000000000:ℚ), (114811559/250000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (11/32:ℚ), (73/800:ℚ), (9/100:ℚ)],![(22192159/125000000:ℚ), (206162877/500000000:ℚ), (205068487/500000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (11/32:ℚ), (121/800:ℚ), (3/100:ℚ)],![(22192159/125000000:ℚ), (45205929/125000000:ℚ), (7200239/15625000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_10 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_12 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_17 x y hx hy).2.2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 8) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip100


namespace HlawkaSeamLowStrip1010

def low : Fin 4 → ℚ := ![(23/50:ℚ), (11/32:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(19/40:ℚ), (1/2:ℚ), (157/1600:ℚ), (9/100:ℚ)]
def profiles : Fin 12 → RayProfile := ![
  ⟨![(23/50:ℚ), (563/1600:ℚ), (157/1600:ℚ), (9/100:ℚ)],![(186933393/1000000000:ℚ), (404384507/1000000000:ℚ), (4086821/10000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (9/25:ℚ), (9/100:ℚ), (9/100:ℚ)],![(17924573/100000000:ℚ), (41057627/100000000:ℚ), (205089/500000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (659/1600:ℚ), (157/1600:ℚ), (3/100:ℚ)],![(7973747/62500000:ℚ), (21100783/50000000:ℚ), (112601097/250000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (23/50:ℚ), (1/25:ℚ), (1/25:ℚ)],![(39682443/500000000:ℚ), (232144329/500000000:ℚ), (57043307/125000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (23/50:ℚ), (1/20:ℚ), (3/100:ℚ)],![(15879569/200000000:ℚ), (460301077/1000000000:ℚ), (230150539/500000000:ℚ)]⟩,
  ⟨![(749/1600:ℚ), (11/32:ℚ), (157/1600:ℚ), (9/100:ℚ)],![(187138551/1000000000:ℚ), (402649413/1000000000:ℚ), (102553009/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)],![(7483247/125000000:ℚ), (472355551/1000000000:ℚ), (467778473/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (11/32:ℚ), (73/800:ℚ), (9/100:ℚ)],![(180455577/1000000000:ℚ), (408236619/1000000000:ℚ), (102826951/250000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (11/32:ℚ), (157/1600:ℚ), (133/1600:ℚ)],![(179151009/1000000000:ℚ), (51230973/125000000:ℚ), (411001207/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (69/200:ℚ), (9/100:ℚ), (9/100:ℚ)],![(44803911/250000000:ℚ), (204318977/500000000:ℚ), (206073201/500000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (127/320:ℚ), (157/1600:ℚ), (3/100:ℚ)],![(127718451/1000000000:ℚ), (41569577/100000000:ℚ), (456585779/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (93/200:ℚ), (3/100:ℚ), (3/100:ℚ)],![(11973501/200000000:ℚ), (472060063/1000000000:ℚ), (29254527/62500000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_1 x y hx hy)
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_16 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_15 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 12) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip1010


namespace HlawkaSeamLowStrip1011

def low : Fin 4 → ℚ := ![(23/50:ℚ), (11/32:ℚ), (157/1600:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(19/40:ℚ), (1/2:ℚ), (1/2:ℚ), (9/100:ℚ)]
def profiles : Fin 8 → RayProfile := ![
  ⟨![(23/50:ℚ), (11/32:ℚ), (17/160:ℚ), (9/100:ℚ)],![(97291527/500000000:ℚ), (399278071/1000000000:ℚ), (3249111/8000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (11/32:ℚ), (133/800:ℚ), (3/100:ℚ)],![(194700319/1000000000:ℚ), (9011217/25000000:ℚ), (444851001/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (563/1600:ℚ), (157/1600:ℚ), (9/100:ℚ)],![(11661959/62500000:ℚ), (81209063/200000000:ℚ), (407363341/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (659/1600:ℚ), (157/1600:ℚ), (3/100:ℚ)],![(63232391/500000000:ℚ), (421312597/1000000000:ℚ), (452222621/1000000000:ℚ)]⟩,
  ⟨![(749/1600:ℚ), (11/32:ℚ), (157/1600:ℚ), (9/100:ℚ)],![(93119349/500000000:ℚ), (202373507/500000000:ℚ), (25563393/62500000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (11/32:ℚ), (157/1600:ℚ), (133/1600:ℚ)],![(177474961/1000000000:ℚ), (102488041/250000000:ℚ), (3300583/8000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (11/32:ℚ), (121/800:ℚ), (3/100:ℚ)],![(178364653/1000000000:ℚ), (360982649/1000000000:ℚ), (230326349/500000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (127/320:ℚ), (157/1600:ℚ), (3/100:ℚ)],![(15805311/125000000:ℚ), (413329187/1000000000:ℚ), (18409133/40000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_9 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_9 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_19 x y hx hy).2.2.2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 8) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip1011


namespace HlawkaSeamLowStrip110

def low : Fin 4 → ℚ := ![(19/40:ℚ), (0:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(49/100:ℚ), (27/80:ℚ), (1/2:ℚ), (9/100:ℚ)]
def profiles : Fin 10 → RayProfile := ![
  ⟨![(19/40:ℚ), (87/400:ℚ), (87/400:ℚ), (9/100:ℚ)],![(298887871/1000000000:ℚ), (60134169/200000000:ℚ), (100110321/250000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (99/400:ℚ), (99/400:ℚ), (3/100:ℚ)],![(273572201/1000000000:ℚ), (270607699/1000000000:ℚ), (4558201/10000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)],![(179692549/1000000000:ℚ), (26306309/62500000:ℚ), (399406507/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)],![(182946937/1000000000:ℚ), (361546189/1000000000:ℚ), (227753437/500000000:ℚ)]⟩,
  ⟨![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)],![(175301353/1000000000:ℚ), (210945103/500000000:ℚ), (402808441/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)],![(294235591/1000000000:ℚ), (293917211/1000000000:ℚ), (205923599/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)],![(13254459/50000000:ℚ), (265114047/1000000000:ℚ), (469796773/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)],![(44175909/250000000:ℚ), (82378231/200000000:ℚ), (411405209/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)],![(84668467/500000000:ℚ), (10384459/25000000:ℚ), (207642353/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)],![(21157651/125000000:ℚ), (360768399/1000000000:ℚ), (469970393/1000000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_5 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_14 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_4 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 10) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip110


namespace HlawkaSeamLowStrip11100

def low : Fin 4 → ℚ := ![(19/40:ℚ), (27/80:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(49/100:ℚ), (321/800:ℚ), (339/3200:ℚ), (9/100:ℚ)]
def profiles : Fin 12 → RayProfile := ![
  ⟨![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)],![(185897277/1000000000:ℚ), (20453703/50000000:ℚ), (405028663/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (339/3200:ℚ), (261/3200:ℚ)],![(185585407/1000000000:ℚ), (401624173/1000000000:ℚ), (20639521/50000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (69/200:ℚ), (9/100:ℚ), (9/100:ℚ)],![(35675931/200000000:ℚ), (204122297/500000000:ℚ), (413375751/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (249/640:ℚ), (339/3200:ℚ), (3/100:ℚ)],![(26782007/200000000:ℚ), (81506607/200000000:ℚ), (45855693/100000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (321/800:ℚ), (99/1600:ℚ), (99/1600:ℚ)],![(121566099/1000000000:ℚ), (109951207/250000000:ℚ), (438629073/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (321/800:ℚ), (3/32:ℚ), (3/100:ℚ)],![(6095813/50000000:ℚ), (209719753/500000000:ℚ), (229322117/500000000:ℚ)]⟩,
  ⟨![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)],![(22316037/125000000:ℚ), (408312751/1000000000:ℚ), (413158953/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)],![(85107043/500000000:ℚ), (207677881/500000000:ℚ), (51803769/125000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (339/3200:ℚ), (213/3200:ℚ)],![(170184099/1000000000:ℚ), (198606813/500000000:ℚ), (17304091/40000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1197/3200:ℚ), (339/3200:ℚ), (3/100:ℚ)],![(134200747/1000000000:ℚ), (397139053/1000000000:ℚ), (2343301/5000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (87/1600:ℚ), (87/1600:ℚ)],![(21465637/200000000:ℚ), (111829717/250000000:ℚ), (445352947/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (63/800:ℚ), (3/100:ℚ)],![(10738561/100000000:ℚ), (423072577/1000000000:ℚ), (469541813/1000000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_2 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_19 x y hx hy).2.1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_6 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 12) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip11100


namespace HlawkaSeamLowStrip111010

def low : Fin 4 → ℚ := ![(19/40:ℚ), (27/80:ℚ), (339/3200:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(49/100:ℚ), (93/256:ℚ), (1/2:ℚ), (9/100:ℚ)]
def profiles : Fin 8 → RayProfile := ![
  ⟨![(19/40:ℚ), (27/80:ℚ), (339/3200:ℚ), (261/3200:ℚ)],![(45444527/250000000:ℚ), (25687319/62500000:ℚ), (101806197/250000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)],![(184421349/1000000000:ℚ), (360387363/1000000000:ℚ), (56898911/125000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (93/256:ℚ), (339/3200:ℚ), (357/6400:ℚ)],![(19661887/125000000:ℚ), (410980353/1000000000:ℚ), (431724551/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (93/256:ℚ), (843/6400:ℚ), (3/100:ℚ)],![(79095063/500000000:ℚ), (385177791/1000000000:ℚ), (456632083/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (339/3200:ℚ), (213/3200:ℚ)],![(84651159/500000000:ℚ), (99106103/250000000:ℚ), (43427327/100000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)],![(169294463/1000000000:ℚ), (180119251/500000000:ℚ), (94093407/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (93/256:ℚ), (339/3200:ℚ), (261/6400:ℚ)],![(71999/500000:ℚ), (198371051/500000000:ℚ), (229629949/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (93/256:ℚ), (747/6400:ℚ), (3/100:ℚ)],![(72018649/500000000:ℚ), (77044531/200000000:ℚ), (470740047/1000000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_6 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_18 x y hx hy).2.2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_2 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 8) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip111010


namespace HlawkaSeamLowStrip111011

def low : Fin 4 → ℚ := ![(19/40:ℚ), (93/256:ℚ), (339/3200:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(49/100:ℚ), (321/800:ℚ), (1/2:ℚ), (9/100:ℚ)]
def profiles : Fin 6 → RayProfile := ![
  ⟨![(19/40:ℚ), (93/256:ℚ), (339/3200:ℚ), (357/6400:ℚ)],![(79937173/500000000:ℚ), (404784759/1000000000:ℚ), (87068179/200000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (93/256:ℚ), (843/6400:ℚ), (3/100:ℚ)],![(158928177/1000000000:ℚ), (24141987/62500000:ℚ), (454800031/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (249/640:ℚ), (339/3200:ℚ), (3/100:ℚ)],![(33407679/250000000:ℚ), (405134447/1000000000:ℚ), (461234837/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (93/256:ℚ), (339/3200:ℚ), (261/6400:ℚ)],![(144083833/1000000000:ℚ), (396382223/1000000000:ℚ), (57441743/125000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (93/256:ℚ), (747/6400:ℚ), (3/100:ℚ)],![(72041889/500000000:ℚ), (192921957/500000000:ℚ), (117518077/250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1197/3200:ℚ), (339/3200:ℚ), (3/100:ℚ)],![(133529783/1000000000:ℚ), (98925609/250000000:ℚ), (470767781/1000000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_3 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_19 x y hx hy).1
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_3 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 6) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip111011


namespace HlawkaSeamLowStrip1111

def low : Fin 4 → ℚ := ![(19/40:ℚ), (321/800:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(49/100:ℚ), (1/2:ℚ), (1/2:ℚ), (9/100:ℚ)]
def profiles : Fin 6 → RayProfile := ![
  ⟨![(19/40:ℚ), (321/800:ℚ), (99/1600:ℚ), (99/1600:ℚ)],![(30890087/250000000:ℚ), (43793991/100000000:ℚ), (219249871/500000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (321/800:ℚ), (3/32:ℚ), (3/100:ℚ)],![(30890087/250000000:ℚ), (419243151/1000000000:ℚ), (457196501/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (93/200:ℚ), (3/100:ℚ), (3/100:ℚ)],![(59763983/1000000000:ℚ), (94690907/200000000:ℚ), (233390741/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (87/1600:ℚ), (87/1600:ℚ)],![(10827691/100000000:ℚ), (88962853/200000000:ℚ), (17876353/40000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (63/800:ℚ), (3/100:ℚ)],![(4329741/40000000:ℚ), (84850791/200000000:ℚ), (11687563/25000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)],![(59763919/1000000000:ℚ), (473309511/1000000000:ℚ), (46692657/100000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_0 x y hx hy)
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_8 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP
  · obtain ⟨c,H⟩ := (HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_11 x y hx hy).2
    refine ⟨c,List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hP := H i
    fin_cases i <;> exact hP

theorem budget (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget criticalQ w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have hNonneg : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have hCap : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have hCap' (i : Fin 6) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by exact_mod_cast hCap i
  have H := scalarBudget_of_profile_mix hq profiles μ hμ hs hNonneg hCap' validCharts
  exact (funext hMix).symm ▸ H

end HlawkaSeamLowStrip1111


theorem critical_budget_low_weight_interior_strip (w : Fin 4 → ℝ) (hSum : (∑ i,w i)=1)
    (h32 : w 3≤w 2) (h21 : w 2≤w 1) (h10 : w 1≤w 0)
    (hLo : (29/100:ℝ)≤w 0) (hHi : w 0≤(49/100:ℝ)) (hMin : (3/100:ℝ)≤w 3) (hMaxMin : w 3≤(9/100:ℝ)) :
    ScalarBudget criticalQ w 1 := by
  have h1lo : 0≤w 1 := by linarith only [hMin,h32,h21]
  have h1hi : w 1≤1/2 := by linarith only [h10,hHi]
  have h2lo : 0≤w 2 := by linarith only [hMin,h32]
  have h2hi : w 2≤1/2 := h21.trans h1hi
  have hOrder : Antitone w := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i
    · exact h10
    · exact h21
    · exact h32
  rcases le_total (w 0) (23/50:ℝ) with hSplit | hSplit
  · rcases le_total (w 0) (11/25:ℝ) with hSplit0 | hSplit0
    · rcases le_total (w 2) (23/120:ℝ) with hSplit00 | hSplit00
      · rcases le_total (w 1) (431/1200:ℝ) with hSplit000 | hSplit000
        · apply HlawkaSeamLowStrip0000.budget w
          refine ⟨by simpa using hSum,?_,hOrder⟩
          intro i
          fin_cases i
          · change ((29/100:ℚ):ℝ)≤w 0 ∧ w 0≤((11/25:ℚ):ℝ)
            push_cast
            exact ⟨hLo,hSplit0⟩
          · change ((0:ℚ):ℝ)≤w 1 ∧ w 1≤((431/1200:ℚ):ℝ)
            push_cast
            exact ⟨h1lo,hSplit000⟩
          · change ((0:ℚ):ℝ)≤w 2 ∧ w 2≤((23/120:ℚ):ℝ)
            push_cast
            exact ⟨h2lo,hSplit00⟩
          · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
            push_cast
            exact ⟨hMin,hMaxMin⟩
        · apply HlawkaSeamLowStrip0001.budget w
          refine ⟨by simpa using hSum,?_,hOrder⟩
          intro i
          fin_cases i
          · change ((29/100:ℚ):ℝ)≤w 0 ∧ w 0≤((11/25:ℚ):ℝ)
            push_cast
            exact ⟨hLo,hSplit0⟩
          · change ((431/1200:ℚ):ℝ)≤w 1 ∧ w 1≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit000,h1hi⟩
          · change ((0:ℚ):ℝ)≤w 2 ∧ w 2≤((23/120:ℚ):ℝ)
            push_cast
            exact ⟨h2lo,hSplit00⟩
          · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
            push_cast
            exact ⟨hMin,hMaxMin⟩
      · apply HlawkaSeamLowStrip001.budget w
        refine ⟨by simpa using hSum,?_,hOrder⟩
        intro i
        fin_cases i
        · change ((29/100:ℚ):ℝ)≤w 0 ∧ w 0≤((11/25:ℚ):ℝ)
          push_cast
          exact ⟨hLo,hSplit0⟩
        · change ((0:ℚ):ℝ)≤w 1 ∧ w 1≤((1/2:ℚ):ℝ)
          push_cast
          exact ⟨h1lo,h1hi⟩
        · change ((23/120:ℚ):ℝ)≤w 2 ∧ w 2≤((1/2:ℚ):ℝ)
          push_cast
          exact ⟨hSplit00,h2hi⟩
        · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
          push_cast
          exact ⟨hMin,hMaxMin⟩
    · rcases le_total (w 1) (137/400:ℝ) with hSplit01 | hSplit01
      · apply HlawkaSeamLowStrip010.budget w
        refine ⟨by simpa using hSum,?_,hOrder⟩
        intro i
        fin_cases i
        · change ((11/25:ℚ):ℝ)≤w 0 ∧ w 0≤((23/50:ℚ):ℝ)
          push_cast
          exact ⟨hSplit0,hSplit⟩
        · change ((0:ℚ):ℝ)≤w 1 ∧ w 1≤((137/400:ℚ):ℝ)
          push_cast
          exact ⟨h1lo,hSplit01⟩
        · change ((0:ℚ):ℝ)≤w 2 ∧ w 2≤((1/2:ℚ):ℝ)
          push_cast
          exact ⟨h2lo,h2hi⟩
        · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
          push_cast
          exact ⟨hMin,hMaxMin⟩
      · rcases le_total (w 2) (91/800:ℝ) with hSplit011 | hSplit011
        · apply HlawkaSeamLowStrip0110.budget w
          refine ⟨by simpa using hSum,?_,hOrder⟩
          intro i
          fin_cases i
          · change ((11/25:ℚ):ℝ)≤w 0 ∧ w 0≤((23/50:ℚ):ℝ)
            push_cast
            exact ⟨hSplit0,hSplit⟩
          · change ((137/400:ℚ):ℝ)≤w 1 ∧ w 1≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit01,h1hi⟩
          · change ((0:ℚ):ℝ)≤w 2 ∧ w 2≤((91/800:ℚ):ℝ)
            push_cast
            exact ⟨h2lo,hSplit011⟩
          · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
            push_cast
            exact ⟨hMin,hMaxMin⟩
        · apply HlawkaSeamLowStrip0111.budget w
          refine ⟨by simpa using hSum,?_,hOrder⟩
          intro i
          fin_cases i
          · change ((11/25:ℚ):ℝ)≤w 0 ∧ w 0≤((23/50:ℚ):ℝ)
            push_cast
            exact ⟨hSplit0,hSplit⟩
          · change ((137/400:ℚ):ℝ)≤w 1 ∧ w 1≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit01,h1hi⟩
          · change ((91/800:ℚ):ℝ)≤w 2 ∧ w 2≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit011,h2hi⟩
          · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
            push_cast
            exact ⟨hMin,hMaxMin⟩
  · rcases le_total (w 0) (19/40:ℝ) with hSplit1 | hSplit1
    · rcases le_total (w 1) (11/32:ℝ) with hSplit10 | hSplit10
      · apply HlawkaSeamLowStrip100.budget w
        refine ⟨by simpa using hSum,?_,hOrder⟩
        intro i
        fin_cases i
        · change ((23/50:ℚ):ℝ)≤w 0 ∧ w 0≤((19/40:ℚ):ℝ)
          push_cast
          exact ⟨hSplit,hSplit1⟩
        · change ((0:ℚ):ℝ)≤w 1 ∧ w 1≤((11/32:ℚ):ℝ)
          push_cast
          exact ⟨h1lo,hSplit10⟩
        · change ((0:ℚ):ℝ)≤w 2 ∧ w 2≤((1/2:ℚ):ℝ)
          push_cast
          exact ⟨h2lo,h2hi⟩
        · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
          push_cast
          exact ⟨hMin,hMaxMin⟩
      · rcases le_total (w 2) (157/1600:ℝ) with hSplit101 | hSplit101
        · apply HlawkaSeamLowStrip1010.budget w
          refine ⟨by simpa using hSum,?_,hOrder⟩
          intro i
          fin_cases i
          · change ((23/50:ℚ):ℝ)≤w 0 ∧ w 0≤((19/40:ℚ):ℝ)
            push_cast
            exact ⟨hSplit,hSplit1⟩
          · change ((11/32:ℚ):ℝ)≤w 1 ∧ w 1≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit10,h1hi⟩
          · change ((0:ℚ):ℝ)≤w 2 ∧ w 2≤((157/1600:ℚ):ℝ)
            push_cast
            exact ⟨h2lo,hSplit101⟩
          · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
            push_cast
            exact ⟨hMin,hMaxMin⟩
        · apply HlawkaSeamLowStrip1011.budget w
          refine ⟨by simpa using hSum,?_,hOrder⟩
          intro i
          fin_cases i
          · change ((23/50:ℚ):ℝ)≤w 0 ∧ w 0≤((19/40:ℚ):ℝ)
            push_cast
            exact ⟨hSplit,hSplit1⟩
          · change ((11/32:ℚ):ℝ)≤w 1 ∧ w 1≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit10,h1hi⟩
          · change ((157/1600:ℚ):ℝ)≤w 2 ∧ w 2≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit101,h2hi⟩
          · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
            push_cast
            exact ⟨hMin,hMaxMin⟩
    · rcases le_total (w 1) (27/80:ℝ) with hSplit11 | hSplit11
      · apply HlawkaSeamLowStrip110.budget w
        refine ⟨by simpa using hSum,?_,hOrder⟩
        intro i
        fin_cases i
        · change ((19/40:ℚ):ℝ)≤w 0 ∧ w 0≤((49/100:ℚ):ℝ)
          push_cast
          exact ⟨hSplit1,hHi⟩
        · change ((0:ℚ):ℝ)≤w 1 ∧ w 1≤((27/80:ℚ):ℝ)
          push_cast
          exact ⟨h1lo,hSplit11⟩
        · change ((0:ℚ):ℝ)≤w 2 ∧ w 2≤((1/2:ℚ):ℝ)
          push_cast
          exact ⟨h2lo,h2hi⟩
        · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
          push_cast
          exact ⟨hMin,hMaxMin⟩
      · rcases le_total (w 1) (321/800:ℝ) with hSplit111 | hSplit111
        · rcases le_total (w 2) (339/3200:ℝ) with hSplit1110 | hSplit1110
          · apply HlawkaSeamLowStrip11100.budget w
            refine ⟨by simpa using hSum,?_,hOrder⟩
            intro i
            fin_cases i
            · change ((19/40:ℚ):ℝ)≤w 0 ∧ w 0≤((49/100:ℚ):ℝ)
              push_cast
              exact ⟨hSplit1,hHi⟩
            · change ((27/80:ℚ):ℝ)≤w 1 ∧ w 1≤((321/800:ℚ):ℝ)
              push_cast
              exact ⟨hSplit11,hSplit111⟩
            · change ((0:ℚ):ℝ)≤w 2 ∧ w 2≤((339/3200:ℚ):ℝ)
              push_cast
              exact ⟨h2lo,hSplit1110⟩
            · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
              push_cast
              exact ⟨hMin,hMaxMin⟩
          · rcases le_total (w 1) (93/256:ℝ) with hSplit11101 | hSplit11101
            · apply HlawkaSeamLowStrip111010.budget w
              refine ⟨by simpa using hSum,?_,hOrder⟩
              intro i
              fin_cases i
              · change ((19/40:ℚ):ℝ)≤w 0 ∧ w 0≤((49/100:ℚ):ℝ)
                push_cast
                exact ⟨hSplit1,hHi⟩
              · change ((27/80:ℚ):ℝ)≤w 1 ∧ w 1≤((93/256:ℚ):ℝ)
                push_cast
                exact ⟨hSplit11,hSplit11101⟩
              · change ((339/3200:ℚ):ℝ)≤w 2 ∧ w 2≤((1/2:ℚ):ℝ)
                push_cast
                exact ⟨hSplit1110,h2hi⟩
              · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
                push_cast
                exact ⟨hMin,hMaxMin⟩
            · apply HlawkaSeamLowStrip111011.budget w
              refine ⟨by simpa using hSum,?_,hOrder⟩
              intro i
              fin_cases i
              · change ((19/40:ℚ):ℝ)≤w 0 ∧ w 0≤((49/100:ℚ):ℝ)
                push_cast
                exact ⟨hSplit1,hHi⟩
              · change ((93/256:ℚ):ℝ)≤w 1 ∧ w 1≤((321/800:ℚ):ℝ)
                push_cast
                exact ⟨hSplit11101,hSplit111⟩
              · change ((339/3200:ℚ):ℝ)≤w 2 ∧ w 2≤((1/2:ℚ):ℝ)
                push_cast
                exact ⟨hSplit1110,h2hi⟩
              · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
                push_cast
                exact ⟨hMin,hMaxMin⟩
        · apply HlawkaSeamLowStrip1111.budget w
          refine ⟨by simpa using hSum,?_,hOrder⟩
          intro i
          fin_cases i
          · change ((19/40:ℚ):ℝ)≤w 0 ∧ w 0≤((49/100:ℚ):ℝ)
            push_cast
            exact ⟨hSplit1,hHi⟩
          · change ((321/800:ℚ):ℝ)≤w 1 ∧ w 1≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit111,h1hi⟩
          · change ((0:ℚ):ℝ)≤w 2 ∧ w 2≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨h2lo,h2hi⟩
          · change ((3/100:ℚ):ℝ)≤w 3 ∧ w 3≤((9/100:ℚ):ℝ)
            push_cast
            exact ⟨hMin,hMaxMin⟩
end

open HlawkaSchatten.Threshold

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      29/100≤w 0 → w 0≤49/100 → 3/100≤w 3 → w 3≤9/100 → B w := by
  intro B w hs h32 h21 h10 hLow hHigh hMin hMax
  exact critical_budget_low_weight_interior_strip w hs h32 h21 h10 hLow hHigh hMin hMax

#print axioms solution
