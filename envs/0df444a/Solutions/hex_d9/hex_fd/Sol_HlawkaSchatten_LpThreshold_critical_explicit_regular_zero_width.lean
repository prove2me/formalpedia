-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_width
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T19:37:13.46305+00:00
-- url     : https://prove2.me/submissions/5246739b-7aad-4008-9b1b-16f949143c1e

import Theorems.hex_ff.hex_d9.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g0
import Theorems.hex_03.hex_b8.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g1
import Theorems.hex_38.hex_36.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g2
import Theorems.hex_5e.hex_08.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g3
import Theorems.hex_ce.hex_1d.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g4
import Theorems.hex_49.hex_58.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g5
import Theorems.hex_fc.hex_5b.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g6
import Theorems.hex_2d.hex_a3.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g7
import Theorems.hex_ac.hex_a4.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g8
import Theorems.hex_b2.hex_55.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g9
import Theorems.hex_96.hex_4c.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g10
import Theorems.hex_5b.hex_72.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g11
import Theorems.hex_27.hex_c1.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g12
import Theorems.hex_d8.hex_03.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g13
import Theorems.hex_cd.hex_1e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g14
import Theorems.hex_27.hex_69.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g15
import Theorems.hex_14.hex_11.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g16
import Theorems.hex_b6.hex_0d.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g17
import Theorems.hex_02.hex_c5.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g18
import Theorems.hex_68.hex_e8.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g19
import Theorems.hex_3f.hex_f9.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g20
import Theorems.hex_36.hex_b3.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g21
import Theorems.hex_0a.hex_75.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g22
import Theorems.hex_a7.hex_09.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g23
import Theorems.hex_64.hex_56.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g24
import Theorems.hex_0f.hex_ca.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g25
import Theorems.hex_08.hex_a6.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g26
import Theorems.hex_15.hex_1f.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g27
import Theorems.hex_de.hex_c2.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g28
import Theorems.hex_bc.hex_2d.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g29
import Theorems.hex_61.hex_ef.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g30
import Theorems.hex_16.hex_24.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g31
import Theorems.hex_b7.hex_f5.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g32
import Theorems.hex_e8.hex_17.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g33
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
import Mathlib.Data.Fintype.EquivFin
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

theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4500000

def reversedZeroWeight {R : Type*} [Ring R] (u : Fin 4 → R) (e : R) : Fin 4 → R :=
  ![(1-e)*u 2,(1-e)*u 1,(1-e)*u 0,e]

def sortedZeroWeight {R : Type*} [Ring R] (u : Fin 4 → R) (e : R) : Fin 4 → R :=
  ![(1-e)*u 0,(1-e)*u 1,(1-e)*u 2,e]

theorem reversedZeroWeight_cast (u : Fin 4 → ℚ) (t : ℚ) (j : Fin 4) :
    ((reversedZeroWeight u t j:ℚ):ℝ)=reversedZeroWeight (fun i => (u i:ℝ)) t j := by
  fin_cases j <;> simp [reversedZeroWeight,Matrix.cons_val_two,Matrix.cons_val_three]

abbrev ExplicitZeroCharts {n : ℕ} (q : ℝ) (P : Fin n → Fin 2 → RayProfile) : Prop :=
  ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 → ∃ h : ℝ, ∀ i e,
    RayBudget q (fun j => ((P i e).weights j:ℝ)) (fun j => ((P i e).coefficients j:ℝ))
      (rayPoint main x y) h

theorem scalarBudget_swap_zero_two {q A : ℝ} {w : Fin 4 → ℝ}
    (h : ScalarBudget q (![w 2,w 1,w 0,w 3]) A) : ScalarBudget q w A := by
  obtain ⟨a,ha,hSum,charts⟩ := h
  let b : Fin 3 → ℝ := ![a 2,a 1,a 0]
  refine ⟨b,?_ ,?_,?_⟩
  · intro j
    fin_cases j <;> exact ha _
  · rw [Fin.sum_univ_three] at hSum ⊢
    change a 2+a 1+a 0≤A
    linarith only [hSum]
  · intro x
    let y : Fin 3 → ℝ := ![-x 2,x 1,-x 0]
    obtain ⟨s,H⟩ := charts y
    refine ⟨s,?_⟩
    have H0 : signCenters (y 0) (y 1) (y 2) 0=signCenters (x 0) (x 1) (x 2) 2 := by
      change -x 2+x 1-x 0= -x 0+x 1-x 2
      ring
    have H1 : signCenters (y 0) (y 1) (y 2) 1=signCenters (x 0) (x 1) (x 2) 1 := by
      change -x 2-x 1-(-x 0)=x 0-x 1-x 2
      ring
    have H2 : signCenters (y 0) (y 1) (y 2) 2=signCenters (x 0) (x 1) (x 2) 0 := by
      change -(-x 2)+x 1-(-x 0)=x 0+x 1+x 2
      ring
    have H3 : signCenters (y 0) (y 1) (y 2) 3=signCenters (x 0) (x 1) (x 2) 3 := by
      change -(-x 2)-x 1+(-x 0)= -x 0-x 1+x 2
      ring
    rw [Fin.sum_univ_four,Fin.sum_univ_three,H0,H1,H2,H3] at H
    change w 2*moment q _+w 1*moment q _+w 0*moment q _+w 3*moment q _≤
      a 0*moment q (-x 2)+a 1*moment q (x 1)+a 2*moment q (-x 0) at H
    simp only [moment_even] at H
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    change _≤a 2*moment q (x 0)+a 1*moment q (x 1)+a 0*moment q (x 2)
    linarith only [H]

theorem explicitZero_of_profile_mix {n : ℕ} {q A t E : ℝ} (hq : 0<q) (hE : 0<E)
    (ht : 0≤t) (hTE : t≤E) (V : Fin n → Fin 4 → ℚ) (P : Fin n → Fin 2 → RayProfile)
    (hLeft : ∀ i j, ((P i 0).weights j:ℝ)=reversedZeroWeight (fun k => (V i k:ℝ)) 0 j)
    (hRight : ∀ i j, ((P i 1).weights j:ℝ)=reversedZeroWeight (fun k => (V i k:ℝ)) E j)
    {u : Fin 4 → ℝ} (m : Fin n → ℝ) (hm : ∀ i,0≤m i) (hSum : ∑ i,m i=1)
    (hV : ∀ j,∑ i,m i*(V i j:ℝ)=u j)
    (hNonneg : ∀ i e j,0≤(P i e).coefficients j)
    (hCap : ∀ i e,(∑ j,((P i e).coefficients j:ℝ))≤A)
    (hCharts : ∀ main x y, |x|≤1 → |y|≤1 → ∃ h : ℝ, ∀ i e,
      RayBudget q (fun j => ((P i e).weights j:ℝ)) (fun j => ((P i e).coefficients j:ℝ))
        (rayPoint main x y) h) :
    ScalarBudget q (sortedZeroWeight u t) A := by
  classical
  let e := (Fintype.equivFin (Fin n × Fin 2)).symm
  let θ := t/E
  have hθ : 0≤θ := div_nonneg ht hE.le
  have hθ' : θ≤1 := div_le_one_of_le₀ hTE hE.le
  have hθE : θ*E=t := div_mul_cancel₀ t hE.ne'
  let s : Fin 2 → ℝ := ![1-θ,θ]
  have hS (j : Fin 2) : 0≤s j := by
    fin_cases j
    · exact sub_nonneg.mpr hθ'
    · exact hθ
  let weights (k : Fin n × Fin 2) := m k.1*s k.2
  let profiles (k : Fin _) := P (e k).1 (e k).2
  let μ (k : Fin _) := weights (e k)
  have hMass : (∑ k,μ k)=1 := by
    change (∑ k,weights (e k))=1
    rw [e.sum_comp,Fintype.sum_prod_type]
    simp only [weights,Fin.sum_univ_two]
    have H (i : Fin n) : m i*s 0+m i*s 1=m i := by
      change m i*(1-θ)+m i*θ=m i
      ring
    simpa only [H] using hSum
  have hCover (j : Fin 4) : (∑ k,μ k*((profiles k).weights j:ℝ))=reversedZeroWeight u t j := by
    change (∑ k,weights (e k)*((P (e k).1 (e k).2).weights j:ℝ))=_
    rw [e.sum_comp (fun k => weights k*((P k.1 k.2).weights j:ℝ)),Fintype.sum_prod_type]
    simp only [weights,Fin.sum_univ_two,hLeft,hRight]
    have row (i : Fin n) : m i*s 0*reversedZeroWeight (fun k => (V i k:ℝ)) 0 j+
        m i*s 1*reversedZeroWeight (fun k => (V i k:ℝ)) E j=
          m i*reversedZeroWeight (fun k => (V i k:ℝ)) t j := by
      fin_cases j <;> simp [s,reversedZeroWeight,Matrix.cons_val_two,Matrix.cons_val_three,←hθE] <;> ring
    simp_rw [row]
    have mixed (k : Fin 4) : (∑ i,m i*((1-t)*(V i k:ℝ)))=(1-t)*u k := by
      calc
        _ = ∑ i,(1-t)*(m i*(V i k:ℝ)) := Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [←Finset.mul_sum,hV]
    fin_cases j
    · exact mixed 2
    · exact mixed 1
    · exact mixed 0
    · change (∑ i,m i*t)=t
      rw [←Finset.sum_mul,hSum,one_mul]
  have H := scalarBudget_of_profile_mix hq profiles μ
    (fun k => mul_nonneg (hm (e k).1) (hS (e k).2)) hMass
    (fun k => hNonneg (e k).1 (e k).2) (fun k => hCap (e k).1 (e k).2) (by
      intro main x y hx hy
      obtain ⟨h,hR⟩ := hCharts main x y hx hy
      refine ⟨h,List.forall_iff_forall_mem.mpr ?_⟩
      intro p hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact hR (e i).1 (e i).2)
  rw [show (fun j => ∑ k,μ k*((profiles k).weights j:ℝ))=reversedZeroWeight u t from funext hCover] at H
  apply scalarBudget_swap_zero_two
  exact H


end HlawkaSchatten.Threshold
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox000

def lower : Fin 4 → ℚ := ![(1/3:ℚ), (0:ℚ), (1/10:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(523/1200:ℚ), (229/600:ℚ), (13/60:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ), (0:ℚ)], ![(523/1200:ℚ), (139/400:ℚ), (13/60:ℚ), (0:ℚ)], ![(523/1200:ℚ), (229/600:ℚ), (73/400:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(16602190581/41943040000:ℚ), (8004457707/20971520000:ℚ), (1866386801/8388608000:ℚ)]⟩], ![⟨![(13/60:ℚ), (139/400:ℚ), (523/1200:ℚ), (0:ℚ)],![(523/1200:ℚ), (139/400:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (13761/40000:ℚ), (17259/40000:ℚ), (1/100:ℚ)],![(2249493223/5242880000:ℚ), (14613612761/41943040000:ℚ), (1866696291/8388608000:ℚ)]⟩], ![⟨![(73/400:ℚ), (229/600:ℚ), (523/1200:ℚ), (0:ℚ)],![(523/1200:ℚ), (229/600:ℚ), (73/400:ℚ)]⟩, ⟨![(7227/40000:ℚ), (7557/20000:ℚ), (17259/40000:ℚ), (1/100:ℚ)],![(4503846671/10485760000:ℚ), (249966951/655360000:ℚ), (1982442113/10485760000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox000
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox001

def lower : Fin 4 → ℚ := ![(523/1200:ℚ), (0:ℚ), (1/10:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(47/100:ℚ), (229/600:ℚ), (13/60:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(523/1200:ℚ), (139/400:ℚ), (13/60:ℚ), (0:ℚ)], ![(523/1200:ℚ), (229/600:ℚ), (73/400:ℚ), (0:ℚ)], ![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ), (0:ℚ)], ![(47/100:ℚ), (229/600:ℚ), (89/600:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(13/60:ℚ), (139/400:ℚ), (523/1200:ℚ), (0:ℚ)],![(523/1200:ℚ), (139/400:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (13761/40000:ℚ), (17259/40000:ℚ), (1/100:ℚ)],![(17921480809/41943040000:ℚ), (7328456793/20971520000:ℚ), (1872929121/8388608000:ℚ)]⟩], ![⟨![(73/400:ℚ), (229/600:ℚ), (523/1200:ℚ), (0:ℚ)],![(523/1200:ℚ), (229/600:ℚ), (73/400:ℚ)]⟩, ⟨![(7227/40000:ℚ), (7557/20000:ℚ), (17259/40000:ℚ), (1/100:ℚ)],![(17921277959/41943040000:ℚ), (16075747089/41943040000:ℚ), (993251869/5242880000:ℚ)]⟩], ![⟨![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19331184387/41943040000:ℚ), (13249104283/41943040000:ℚ), (936275133/4194304000:ℚ)]⟩], ![⟨![(89/600:ℚ), (229/600:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (229/600:ℚ), (89/600:ℚ)]⟩, ⟨![(2937/20000:ℚ), (7557/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19316814437/41943040000:ℚ), (8047348407/20971520000:ℚ), (6531528749/41943040000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox001
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox010000

def lower : Fin 4 → ℚ := ![(1/3:ℚ), (229/600:ℚ), (1/10:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(699/1600:ℚ), (499/1200:ℚ), (19/120:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(511/1200:ℚ), (499/1200:ℚ), (19/120:ℚ), (0:ℚ)], ![(699/1600:ℚ), (1943/4800:ℚ), (19/120:ℚ), (0:ℚ)], ![(699/1600:ℚ), (499/1200:ℚ), (707/4800:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(19/120:ℚ), (499/1200:ℚ), (511/1200:ℚ), (0:ℚ)],![(511/1200:ℚ), (499/1200:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (16467/40000:ℚ), (16863/40000:ℚ), (1/100:ℚ)],![(40460121746951/96000000000000:ℚ), (39622177972859/96000000000000:ℚ), (1591770028019/9600000000000:ℚ)]⟩], ![⟨![(19/120:ℚ), (1943/4800:ℚ), (699/1600:ℚ), (0:ℚ)],![(699/1600:ℚ), (1943/4800:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (64119/160000:ℚ), (69201/160000:ℚ), (1/100:ℚ)],![(2648481284020303/6144000000000000:ℚ), (2476432208422057/6144000000000000:ℚ), (25477162688941/153600000000000:ℚ)]⟩], ![⟨![(707/4800:ℚ), (499/1200:ℚ), (699/1600:ℚ), (0:ℚ)],![(699/1600:ℚ), (499/1200:ℚ), (707/4800:ℚ)]⟩, ⟨![(23331/160000:ℚ), (16467/40000:ℚ), (69201/160000:ℚ), (1/100:ℚ)],![(2651883927218059/6144000000000000:ℚ), (634893930771553/1536000000000000:ℚ), (952540349695729/6144000000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox010000
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox010001

def lower : Fin 4 → ℚ := ![(699/1600:ℚ), (229/600:ℚ), (1/10:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(43/96:ℚ), (499/1200:ℚ), (19/120:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(699/1600:ℚ), (1943/4800:ℚ), (19/120:ℚ), (0:ℚ)], ![(699/1600:ℚ), (499/1200:ℚ), (707/4800:ℚ), (0:ℚ)], ![(43/96:ℚ), (63/160:ℚ), (19/120:ℚ), (0:ℚ)], ![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(19/120:ℚ), (1943/4800:ℚ), (699/1600:ℚ), (0:ℚ)],![(699/1600:ℚ), (1943/4800:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (64119/160000:ℚ), (69201/160000:ℚ), (1/100:ℚ)],![(2648481284020303/6144000000000000:ℚ), (2476432208422057/6144000000000000:ℚ), (25477162688941/153600000000000:ℚ)]⟩], ![⟨![(707/4800:ℚ), (499/1200:ℚ), (699/1600:ℚ), (0:ℚ)],![(699/1600:ℚ), (499/1200:ℚ), (707/4800:ℚ)]⟩, ⟨![(23331/160000:ℚ), (16467/40000:ℚ), (69201/160000:ℚ), (1/100:ℚ)],![(2651883927218059/6144000000000000:ℚ), (634893930771553/1536000000000000:ℚ), (952540349695729/6144000000000000:ℚ)]⟩], ![⟨![(19/120:ℚ), (63/160:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (63/160:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (6237/16000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(108292618429/245760000000:ℚ), (2416873143079/6144000000000:ℚ), (254952849049/1536000000000:ℚ)]⟩], ![⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩, ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox010001
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox010010

def lower : Fin 4 → ℚ := ![(43/96:ℚ), (229/600:ℚ), (1/10:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(47/100:ℚ), (499/1200:ℚ), (109/800:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ), (0:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ), (0:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩, ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩], ![⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩, ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩], ![⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩, ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox010010
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox010011

def lower : Fin 4 → ℚ := ![(43/96:ℚ), (229/600:ℚ), (109/800:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(47/100:ℚ), (499/1200:ℚ), (19/120:ℚ), (0:ℚ)]
def normalized : Fin 5 → Fin 4 → ℚ := ![![(43/96:ℚ), (63/160:ℚ), (19/120:ℚ), (0:ℚ)], ![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ), (0:ℚ)], ![(23/50:ℚ), (229/600:ℚ), (19/120:ℚ), (0:ℚ)], ![(47/100:ℚ), (229/600:ℚ), (89/600:ℚ), (0:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ), (0:ℚ)]]
def profiles : Fin 5 → Fin 2 → RayProfile := ![![⟨![(19/120:ℚ), (63/160:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (63/160:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (6237/16000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(73948737/167772160:ℚ), (3301212361/8388608000:ℚ), (1389958789/8388608000:ℚ)]⟩], ![⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩, ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(738950763/1677721600:ℚ), (17432276017/41943040000:ℚ), (1509248727/10485760000:ℚ)]⟩], ![⟨![(19/120:ℚ), (229/600:ℚ), (23/50:ℚ), (0:ℚ)],![(23/50:ℚ), (229/600:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (7557/20000:ℚ), (2277/5000:ℚ), (1/100:ℚ)],![(9480067233/20971520000:ℚ), (16029059239/41943040000:ℚ), (1390769259/8388608000:ℚ)]⟩], ![⟨![(89/600:ℚ), (229/600:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (229/600:ℚ), (89/600:ℚ)]⟩, ⟨![(2937/20000:ℚ), (7557/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19390934787/41943040000:ℚ), (16017019989/41943040000:ℚ), (816885653/5242880000:ℚ)]⟩], ![⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩, ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19352825737/41943040000:ℚ), (3309807871/8388608000:ℚ), (1510293727/10485760000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 5) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 5) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox010011
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox01010

def lower : Fin 4 → ℚ := ![(1/3:ℚ), (499/1200:ℚ), (1/10:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(47/100:ℚ), (1/2:ℚ), (31/240:ℚ), (0:ℚ)]
def normalized : Fin 5 → Fin 4 → ℚ := ![![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ), (0:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ), (0:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ), (0:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ), (0:ℚ)], ![(47/100:ℚ), (43/100:ℚ), (1/10:ℚ), (0:ℚ)]]
def profiles : Fin 5 → Fin 2 → RayProfile := ![![⟨![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)],![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)]⟩, ⟨![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)],![(1802234943/4194304000:ℚ), (454174677/1048576000:ℚ), (575370349/4194304000:ℚ)]⟩], ![⟨![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)]⟩, ⟨![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(232685229/524288000:ℚ), (3756390879/8388608000:ℚ), (909253457/8388608000:ℚ)]⟩], ![⟨![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)],![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)]⟩, ⟨![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)],![(18780999393/41943040000:ℚ), (2175908999/5242880000:ℚ), (1150953723/8388608000:ℚ)]⟩], ![⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩, ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(9705881931/20971520000:ℚ), (4349371773/10485760000:ℚ), (2566894523/20971520000:ℚ)]⟩], ![⟨![(1/10:ℚ), (43/100:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (43/100:ℚ), (1/10:ℚ)]⟩, ⟨![(99/1000:ℚ), (4257/10000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(2427809839/5242880000:ℚ), (17972295103/41943040000:ℚ), (909653237/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 5) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 5) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox01010
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox010110

def lower : Fin 4 → ℚ := ![(1/3:ℚ), (499/1200:ℚ), (31/240:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(1051/2400:ℚ), (1/2:ℚ), (19/120:ℚ), (0:ℚ)]
def normalized : Fin 5 → Fin 4 → ℚ := ![![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ), (0:ℚ)], ![(511/1200:ℚ), (499/1200:ℚ), (19/120:ℚ), (0:ℚ)], ![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ), (0:ℚ)], ![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ), (0:ℚ)], ![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ), (0:ℚ)]]
def profiles : Fin 5 → Fin 2 → RayProfile := ![![⟨![(19/120:ℚ), (101/240:ℚ), (101/240:ℚ), (0:ℚ)],![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (3333/8000:ℚ), (3333/8000:ℚ), (1/100:ℚ)],![(320331577513/768000000000:ℚ), (320331577513/768000000000:ℚ), (63668422487/384000000000:ℚ)]⟩], ![⟨![(19/120:ℚ), (499/1200:ℚ), (511/1200:ℚ), (0:ℚ)],![(511/1200:ℚ), (499/1200:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (16467/40000:ℚ), (16863/40000:ℚ), (1/100:ℚ)],![(40460121746951/96000000000000:ℚ), (39622177972859/96000000000000:ℚ), (1591770028019/9600000000000:ℚ)]⟩], ![⟨![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)],![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)]⟩, ⟨![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)],![(2650381079237/6144000000000:ℚ), (2650381079237/6144000000000:ℚ), (421618920763/3072000000000:ℚ)]⟩], ![⟨![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)]⟩, ⟨![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)]⟩], ![⟨![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)]⟩, ⟨![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 5) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 5) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox010110
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox010111

def lower : Fin 4 → ℚ := ![(1051/2400:ℚ), (499/1200:ℚ), (31/240:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(47/100:ℚ), (1/2:ℚ), (19/120:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ), (0:ℚ)], ![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ), (0:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)]⟩, ⟨![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)]⟩], ![⟨![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)]⟩, ⟨![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)]⟩], ![⟨![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)],![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)]⟩, ⟨![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)],![(21513889239173/48000000000000:ℚ), (39787303736599/96000000000000:ℚ), (2636983557011/19200000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox010111
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox011

def lower : Fin 4 → ℚ := ![(1/3:ℚ), (229/600:ℚ), (19/120:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(47/100:ℚ), (1/2:ℚ), (13/60:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(47/120:ℚ), (47/120:ℚ), (13/60:ℚ), (0:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ), (0:ℚ)], ![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ), (0:ℚ)], ![(23/50:ℚ), (229/600:ℚ), (19/120:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(13/60:ℚ), (47/120:ℚ), (47/120:ℚ), (0:ℚ)],![(47/120:ℚ), (47/120:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (1551/4000:ℚ), (1551/4000:ℚ), (1/100:ℚ)],![(1624161241/4194304000:ℚ), (3269333597/8388608000:ℚ), (1870951921/8388608000:ℚ)]⟩], ![⟨![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8315614053/20971520000:ℚ), (7978526007/20971520000:ℚ), (233868997/1048576000:ℚ)]⟩], ![⟨![(19/120:ℚ), (101/240:ℚ), (101/240:ℚ), (0:ℚ)],![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (3333/8000:ℚ), (3333/8000:ℚ), (1/100:ℚ)],![(1742709729/4194304000:ℚ), (1758339339/4194304000:ℚ), (173313733/1048576000:ℚ)]⟩], ![⟨![(19/120:ℚ), (229/600:ℚ), (23/50:ℚ), (0:ℚ)],![(23/50:ℚ), (229/600:ℚ), (19/120:ℚ)]⟩, ⟨![(627/4000:ℚ), (7557/20000:ℚ), (2277/5000:ℚ), (1/100:ℚ)],![(19053438441/41943040000:ℚ), (7978526207/20971520000:ℚ), (1386509829/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox011
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox100

def lower : Fin 4 → ℚ := ![(1/3:ℚ), (0:ℚ), (13/60:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(241/600:ℚ), (1/2:ℚ), (11/40:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ), (0:ℚ)], ![(47/120:ℚ), (47/120:ℚ), (13/60:ℚ), (0:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ), (0:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)],![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)]⟩, ⟨![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)],![(376469987/1048576000:ℚ), (1517624883/4194304000:ℚ), (1170799169/4194304000:ℚ)]⟩], ![⟨![(13/60:ℚ), (47/120:ℚ), (47/120:ℚ), (0:ℚ)],![(47/120:ℚ), (47/120:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (1551/4000:ℚ), (1551/4000:ℚ), (1/100:ℚ)],![(812937653/2097152000:ℚ), (819500703/2097152000:ℚ), (116178411/524288000:ℚ)]⟩], ![⟨![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)]⟩, ⟨![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8334875953/20971520000:ℚ), (847783019/2621440000:ℚ), (1170875979/4194304000:ℚ)]⟩], ![⟨![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8336673803/20971520000:ℚ), (7986967057/20971520000:ℚ), (232393957/1048576000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox100
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox101

def lower : Fin 4 → ℚ := ![(1/3:ℚ), (0:ℚ), (11/40:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(241/600:ℚ), (1/2:ℚ), (1/3:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)], ![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ), (0:ℚ)], ![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ), (0:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)],![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)]⟩, ⟨![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)],![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)]⟩], ![⟨![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)],![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)]⟩, ⟨![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)],![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)]⟩], ![⟨![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)]⟩, ⟨![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)]⟩], ![⟨![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)]⟩, ⟨![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox101
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitZeroBox11

def lower : Fin 4 → ℚ := ![(241/600:ℚ), (0:ℚ), (13/60:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(47/100:ℚ), (1/2:ℚ), (1/3:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ), (0:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ), (0:ℚ)], ![(47/100:ℚ), (53/200:ℚ), (53/200:ℚ), (0:ℚ)], ![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)]⟩, ⟨![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8269752303/20971520000:ℚ), (12678640997/41943040000:ℚ), (12724894397/41943040000:ℚ)]⟩], ![⟨![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8274687903/20971520000:ℚ), (8047898407/20971520000:ℚ), (464893369/2097152000:ℚ)]⟩], ![⟨![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (53/200:ℚ), (53/200:ℚ)]⟩, ⟨![(5247/20000:ℚ), (5247/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19372965737/41943040000:ℚ), (11267979819/41943040000:ℚ), (2825523611/10485760000:ℚ)]⟩], ![⟨![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)]⟩, ⟨![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19373290487/41943040000:ℚ), (6630750779/20971520000:ℚ), (1861649591/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitZeroBox11
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 12000000

structure ExplicitRegularZeroCertificates : Prop where
  box000 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox000.profiles
  box001 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox001.profiles
  box010000 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox010000.profiles
  box010001 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox010001.profiles
  box010010 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox010010.profiles
  box010011 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox010011.profiles
  box01010 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox01010.profiles
  box010110 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox010110.profiles
  box010111 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox010111.profiles
  box011 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox011.profiles
  box100 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox100.profiles
  box101 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox101.profiles
  box11 : ExplicitZeroCharts criticalQ HlawkaExplicitZeroBox11.profiles

theorem critical_budget_explicit_regular_zero (checks : ExplicitRegularZeroCertificates)
    (w : Fin 4 → ℝ) (hs : (∑ i,w i)=1) (he₀ : 0≤w 3) (he₁ : w 3≤1/100)
    (hw21 : w 2≤w 1) (hw10 : w 1≤w 0)
    (hLo : 1/10≤w 2/(1-w 3)) (hHi : w 0/(1-w 3)≤47/100) : ScalarBudget criticalQ w 1 := by
  have hDen : 0<1-w 3 := by linarith only [he₁]
  let u : Fin 4 → ℝ := ![w 0/(1-w 3),w 1/(1-w 3),w 2/(1-w 3),0]
  have hEq : sortedZeroWeight u (w 3)=w := by
    funext j
    fin_cases j
    · change (1-w 3)*(w 0/(1-w 3))=w 0
      field_simp [hDen.ne']
    · change (1-w 3)*(w 1/(1-w 3))=w 1
      field_simp [hDen.ne']
    · change (1-w 3)*(w 2/(1-w 3))=w 2
      field_simp [hDen.ne']
    · rfl
  have h123 : u 0+u 1+u 2=1 := by
    rw [Fin.sum_univ_four] at hs
    change w 0/(1-w 3)+w 1/(1-w 3)+w 2/(1-w 3)=1
    rw [←add_div,←add_div,div_eq_iff hDen.ne']
    linarith only [hs]
  have hu21 : u 2≤u 1 := div_le_div_of_nonneg_right hw21 hDen.le
  have hu10 : u 1≤u 0 := div_le_div_of_nonneg_right hw10 hDen.le
  have hSum : (∑ i,u i)=1 := by rw [Fin.sum_univ_four]; exact (add_zero _).trans h123
  have h0Lo : 1/3≤u 0 := by linarith only [h123,hu21,hu10]
  have h0Hi : u 0≤47/100 := hHi
  have h2Lo : 1/10≤u 2 := hLo
  have h2Hi : u 2≤1/3 := by linarith only [h123,hu21,hu10]
  have h1Lo : 0≤u 1 := by linarith only [h2Lo,hu21]
  have h1Hi : u 1≤1/2 := by linarith only [hu10,h0Hi]
  have h3Lo : 0≤u 3 := le_rfl
  have h3Hi : u 3≤0 := le_rfl
  have hOrder : Antitone u := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i
    · exact hu10
    · exact hu21
    · exact (by norm_num : (0:ℝ)≤1/10).trans h2Lo
  rw [←hEq]
  rcases le_total (u 2) (13/60:ℝ) with hSplit | hSplit
  · rcases le_total (u 1) (229/600:ℝ) with hSplit0 | hSplit0
    · rcases le_total (u 0) (523/1200:ℝ) with hSplit00 | hSplit00
      · apply HlawkaExplicitZeroBox000.budget checks.box000 ?_ he₀ he₁
        refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
        intro j
        fin_cases j
        · change ((1/3:ℚ):ℝ)≤u 0 ∧ u 0≤((523/1200:ℚ):ℝ)
          push_cast
          exact ⟨h0Lo,hSplit00⟩
        · change ((0:ℚ):ℝ)≤u 1 ∧ u 1≤((229/600:ℚ):ℝ)
          push_cast
          exact ⟨h1Lo,hSplit0⟩
        · change ((1/10:ℚ):ℝ)≤u 2 ∧ u 2≤((13/60:ℚ):ℝ)
          push_cast
          exact ⟨h2Lo,hSplit⟩
        · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
          push_cast
          exact ⟨h3Lo,h3Hi⟩
      · apply HlawkaExplicitZeroBox001.budget checks.box001 ?_ he₀ he₁
        refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
        intro j
        fin_cases j
        · change ((523/1200:ℚ):ℝ)≤u 0 ∧ u 0≤((47/100:ℚ):ℝ)
          push_cast
          exact ⟨hSplit00,h0Hi⟩
        · change ((0:ℚ):ℝ)≤u 1 ∧ u 1≤((229/600:ℚ):ℝ)
          push_cast
          exact ⟨h1Lo,hSplit0⟩
        · change ((1/10:ℚ):ℝ)≤u 2 ∧ u 2≤((13/60:ℚ):ℝ)
          push_cast
          exact ⟨h2Lo,hSplit⟩
        · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
          push_cast
          exact ⟨h3Lo,h3Hi⟩
    · rcases le_total (u 2) (19/120:ℝ) with hSplit01 | hSplit01
      · rcases le_total (u 1) (499/1200:ℝ) with hSplit010 | hSplit010
        · rcases le_total (u 0) (43/96:ℝ) with hSplit0100 | hSplit0100
          · rcases le_total (u 0) (699/1600:ℝ) with hSplit01000 | hSplit01000
            · apply HlawkaExplicitZeroBox010000.budget checks.box010000 ?_ he₀ he₁
              refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
              intro j
              fin_cases j
              · change ((1/3:ℚ):ℝ)≤u 0 ∧ u 0≤((699/1600:ℚ):ℝ)
                push_cast
                exact ⟨h0Lo,hSplit01000⟩
              · change ((229/600:ℚ):ℝ)≤u 1 ∧ u 1≤((499/1200:ℚ):ℝ)
                push_cast
                exact ⟨hSplit0,hSplit010⟩
              · change ((1/10:ℚ):ℝ)≤u 2 ∧ u 2≤((19/120:ℚ):ℝ)
                push_cast
                exact ⟨h2Lo,hSplit01⟩
              · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                push_cast
                exact ⟨h3Lo,h3Hi⟩
            · apply HlawkaExplicitZeroBox010001.budget checks.box010001 ?_ he₀ he₁
              refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
              intro j
              fin_cases j
              · change ((699/1600:ℚ):ℝ)≤u 0 ∧ u 0≤((43/96:ℚ):ℝ)
                push_cast
                exact ⟨hSplit01000,hSplit0100⟩
              · change ((229/600:ℚ):ℝ)≤u 1 ∧ u 1≤((499/1200:ℚ):ℝ)
                push_cast
                exact ⟨hSplit0,hSplit010⟩
              · change ((1/10:ℚ):ℝ)≤u 2 ∧ u 2≤((19/120:ℚ):ℝ)
                push_cast
                exact ⟨h2Lo,hSplit01⟩
              · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                push_cast
                exact ⟨h3Lo,h3Hi⟩
          · rcases le_total (u 2) (109/800:ℝ) with hSplit01001 | hSplit01001
            · apply HlawkaExplicitZeroBox010010.budget checks.box010010 ?_ he₀ he₁
              refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
              intro j
              fin_cases j
              · change ((43/96:ℚ):ℝ)≤u 0 ∧ u 0≤((47/100:ℚ):ℝ)
                push_cast
                exact ⟨hSplit0100,h0Hi⟩
              · change ((229/600:ℚ):ℝ)≤u 1 ∧ u 1≤((499/1200:ℚ):ℝ)
                push_cast
                exact ⟨hSplit0,hSplit010⟩
              · change ((1/10:ℚ):ℝ)≤u 2 ∧ u 2≤((109/800:ℚ):ℝ)
                push_cast
                exact ⟨h2Lo,hSplit01001⟩
              · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                push_cast
                exact ⟨h3Lo,h3Hi⟩
            · apply HlawkaExplicitZeroBox010011.budget checks.box010011 ?_ he₀ he₁
              refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
              intro j
              fin_cases j
              · change ((43/96:ℚ):ℝ)≤u 0 ∧ u 0≤((47/100:ℚ):ℝ)
                push_cast
                exact ⟨hSplit0100,h0Hi⟩
              · change ((229/600:ℚ):ℝ)≤u 1 ∧ u 1≤((499/1200:ℚ):ℝ)
                push_cast
                exact ⟨hSplit0,hSplit010⟩
              · change ((109/800:ℚ):ℝ)≤u 2 ∧ u 2≤((19/120:ℚ):ℝ)
                push_cast
                exact ⟨hSplit01001,hSplit01⟩
              · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                push_cast
                exact ⟨h3Lo,h3Hi⟩
        · rcases le_total (u 2) (31/240:ℝ) with hSplit0101 | hSplit0101
          · apply HlawkaExplicitZeroBox01010.budget checks.box01010 ?_ he₀ he₁
            refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
            intro j
            fin_cases j
            · change ((1/3:ℚ):ℝ)≤u 0 ∧ u 0≤((47/100:ℚ):ℝ)
              push_cast
              exact ⟨h0Lo,h0Hi⟩
            · change ((499/1200:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
              push_cast
              exact ⟨hSplit010,h1Hi⟩
            · change ((1/10:ℚ):ℝ)≤u 2 ∧ u 2≤((31/240:ℚ):ℝ)
              push_cast
              exact ⟨h2Lo,hSplit0101⟩
            · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
              push_cast
              exact ⟨h3Lo,h3Hi⟩
          · rcases le_total (u 0) (1051/2400:ℝ) with hSplit01011 | hSplit01011
            · apply HlawkaExplicitZeroBox010110.budget checks.box010110 ?_ he₀ he₁
              refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
              intro j
              fin_cases j
              · change ((1/3:ℚ):ℝ)≤u 0 ∧ u 0≤((1051/2400:ℚ):ℝ)
                push_cast
                exact ⟨h0Lo,hSplit01011⟩
              · change ((499/1200:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
                push_cast
                exact ⟨hSplit010,h1Hi⟩
              · change ((31/240:ℚ):ℝ)≤u 2 ∧ u 2≤((19/120:ℚ):ℝ)
                push_cast
                exact ⟨hSplit0101,hSplit01⟩
              · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                push_cast
                exact ⟨h3Lo,h3Hi⟩
            · apply HlawkaExplicitZeroBox010111.budget checks.box010111 ?_ he₀ he₁
              refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
              intro j
              fin_cases j
              · change ((1051/2400:ℚ):ℝ)≤u 0 ∧ u 0≤((47/100:ℚ):ℝ)
                push_cast
                exact ⟨hSplit01011,h0Hi⟩
              · change ((499/1200:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
                push_cast
                exact ⟨hSplit010,h1Hi⟩
              · change ((31/240:ℚ):ℝ)≤u 2 ∧ u 2≤((19/120:ℚ):ℝ)
                push_cast
                exact ⟨hSplit0101,hSplit01⟩
              · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                push_cast
                exact ⟨h3Lo,h3Hi⟩
      · apply HlawkaExplicitZeroBox011.budget checks.box011 ?_ he₀ he₁
        refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
        intro j
        fin_cases j
        · change ((1/3:ℚ):ℝ)≤u 0 ∧ u 0≤((47/100:ℚ):ℝ)
          push_cast
          exact ⟨h0Lo,h0Hi⟩
        · change ((229/600:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
          push_cast
          exact ⟨hSplit0,h1Hi⟩
        · change ((19/120:ℚ):ℝ)≤u 2 ∧ u 2≤((13/60:ℚ):ℝ)
          push_cast
          exact ⟨hSplit01,hSplit⟩
        · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
          push_cast
          exact ⟨h3Lo,h3Hi⟩
  · rcases le_total (u 0) (241/600:ℝ) with hSplit1 | hSplit1
    · rcases le_total (u 2) (11/40:ℝ) with hSplit10 | hSplit10
      · apply HlawkaExplicitZeroBox100.budget checks.box100 ?_ he₀ he₁
        refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
        intro j
        fin_cases j
        · change ((1/3:ℚ):ℝ)≤u 0 ∧ u 0≤((241/600:ℚ):ℝ)
          push_cast
          exact ⟨h0Lo,hSplit1⟩
        · change ((0:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
          push_cast
          exact ⟨h1Lo,h1Hi⟩
        · change ((13/60:ℚ):ℝ)≤u 2 ∧ u 2≤((11/40:ℚ):ℝ)
          push_cast
          exact ⟨hSplit,hSplit10⟩
        · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
          push_cast
          exact ⟨h3Lo,h3Hi⟩
      · apply HlawkaExplicitZeroBox101.budget checks.box101 ?_ he₀ he₁
        refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
        intro j
        fin_cases j
        · change ((1/3:ℚ):ℝ)≤u 0 ∧ u 0≤((241/600:ℚ):ℝ)
          push_cast
          exact ⟨h0Lo,hSplit1⟩
        · change ((0:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
          push_cast
          exact ⟨h1Lo,h1Hi⟩
        · change ((11/40:ℚ):ℝ)≤u 2 ∧ u 2≤((1/3:ℚ):ℝ)
          push_cast
          exact ⟨hSplit10,h2Hi⟩
        · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
          push_cast
          exact ⟨h3Lo,h3Hi⟩
    · apply HlawkaExplicitZeroBox11.budget checks.box11 ?_ he₀ he₁
      refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
      intro j
      fin_cases j
      · change ((241/600:ℚ):ℝ)≤u 0 ∧ u 0≤((47/100:ℚ):ℝ)
        push_cast
        exact ⟨hSplit1,h0Hi⟩
      · change ((0:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
        push_cast
        exact ⟨h1Lo,h1Hi⟩
      · change ((13/60:ℚ):ℝ)≤u 2 ∧ u 2≤((1/3:ℚ):ℝ)
        push_cast
        exact ⟨hSplit,h2Hi⟩
      · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
        push_cast
        exact ⟨h3Lo,h3Hi⟩
end

section
open HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 12000000

theorem explicitRegularZeroCertificates : ExplicitRegularZeroCertificates where
  box000 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g27 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g32 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g9 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box001 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g28 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g24 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g6 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box010000 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g32 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g31 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g26 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box010001 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g30 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g21 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g23 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box010010 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g25 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g8 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box010011 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g27 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g31 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g5 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
  box01010 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g22 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g30 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
  box010110 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g33 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g29 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g14 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
  box010111 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g28 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g11 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g15 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box011 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g18 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g20 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g12 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box100 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g19 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g17 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g13 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box101 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g7 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g10 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box11 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g16 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g3 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g2 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7

theorem critical_budget_verified_explicit_regular_zero :
    ∀ (w : Fin 4 → ℝ) (hs : (∑ i,w i)=1) (he₀ : 0≤w 3) (he₁ : w 3≤1/100)
    (hw21 : w 2≤w 1) (hw10 : w 1≤w 0)
    (hLo : 1/10≤w 2/(1-w 3)) (hHi : w 0/(1-w 3)≤47/100), ScalarBudget criticalQ w 1 :=
  critical_budget_explicit_regular_zero explicitRegularZeroCertificates
end

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0≤w 3 → w 3≤1/100 → w 2≤w 1 → w 1≤w 0 →
      1/10≤w 2/(1-w 3) → w 0/(1-w 3)≤47/100 → B w := by
  intro B w hSum hZero hWidth h₂ h₁ hMin hMax
  exact critical_budget_verified_explicit_regular_zero
    w hSum hZero hWidth h₂ h₁ hMin hMax

#print axioms solution
