-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g35
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:05:10.414569+00:00
-- url     : https://prove2.me/submissions/0706426f-16b0-45f8-9ea5-16283e74ab43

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

structure PackedPowerRow where
  center : ℕ × ℕ
  left : ℕ × ℕ
  right : ℕ × ℕ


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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def blendCap (a b c : ℚ) : ℚ :=
  if c ≤ |a-b| then max a b else b+(a-b+c)^2/(4*c)

private theorem blend_le_max {a b c θ : ℝ} (hc : c ≤ |a-b|)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    θ*a+(1-θ)*b+c*θ*(1-θ) ≤ max a b := by
  have hθc := sub_nonneg.mpr hθ'
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hc
    rw [max_eq_left h]
    have h₀ := (mul_le_mul_of_nonneg_right hc hθ).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr h) hθ')
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hθc (sub_nonpos.mpr h₀)
    nlinarith only [h₁]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hc
    rw [max_eq_right h]
    have hab : 0 ≤ -(a-b) := neg_nonneg.mpr (sub_nonpos.mpr h)
    have h₀ := (mul_le_mul_of_nonneg_right hc hθc).trans
      (mul_le_of_le_one_right hab (by linarith only [hθ]))
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hθ (sub_nonpos.mpr h₀)
    nlinarith only [h₁]

theorem blendCap_sound (a b c : ℚ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    θ*(a:ℝ)+(1-θ)*(b:ℝ)+(c:ℝ)*θ*(1-θ) ≤ (blendCap a b c:ℝ) := by
  unfold blendCap
  split
  · rename_i h
    push_cast
    exact blend_le_max (by exact_mod_cast h) hθ hθ'
  · rename_i h
    push_cast
    have hc : |(a:ℝ)-(b:ℝ)| < (c:ℝ) := by exact_mod_cast lt_of_not_ge h
    have hC : 0 < 4*(c:ℝ) := mul_pos (by norm_num) ((abs_nonneg _).trans_lt hc)
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ hC).2
    nlinarith only [sq_nonneg (2*(c:ℝ)*θ-((a:ℝ)-(b:ℝ)+(c:ℝ)))]

theorem exists_blend {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = θ*a + (1-θ)*b := by
  by_cases he : a = b
  · have hx := le_antisymm (he ▸ ha) hb
    exact ⟨0, le_rfl, zero_le_one, by simp [← hx]⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  refine ⟨(b-x)/(b-a), div_nonneg (sub_nonneg.mpr hb) hd.le, (div_le_one hd).mpr ?_, ?_⟩
  · linarith
  · field_simp [hd.ne']
    ring

def MomentBlendGap (q a b cap : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) ≤ cap*θ*(1-θ)

theorem momentBlendGap_uniform {q a b cap : ℝ} (hq : 1 < q) (hq₂ : q ≤ 2)
    (hab : a ≤ b) (hcap : 4*moment q ((b-a)/2) ≤ cap) : MomentBlendGap q a b cap := by
  intro θ hθ hθ'
  have H := moment_jensen_gap hq hq₂ hθ hθ' hab
  nlinarith only [H, mul_le_mul_of_nonneg_right hcap (mul_nonneg hθ (sub_nonneg.mpr hθ'))]

theorem momentBlendGap_separated {q a b B cap : ℝ} (hq : 1 < q) (hq₂ : q ≤ 2)
    (hB : 0 < B) (hs : (B ≤ a ∧ B ≤ b) ∨ (a ≤ -B ∧ b ≤ -B))
    (hcap : q*(q-1)/2*B^(q-2)*(b-a)^2 ≤ cap) : MomentBlendGap q a b cap := by
  intro θ hθ hθ'
  have H := moment_jensen_gap_upper_of_separation hq hq₂ hB hs hθ hθ'
  nlinarith only [H, mul_le_mul_of_nonneg_right hcap (mul_nonneg hθ (sub_nonneg.mpr hθ'))]

theorem affineMomentResidual_blend {n : ℕ} {q a b ax k upper : ℝ}
    (w offset slope radius curvature : Fin n → ℝ) (hq : 1 < q) (hq₂ : q ≤ 2)
    (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax)
    (hr : ∀ i, 0 < radius i)
    (ha : ∀ i, |offset i+slope i*a| ≤ radius i)
    (hb : ∀ i, |offset i+slope i*b| ≤ radius i)
    (hcurv : ∀ i, curvature i ≤ q*(q-1)/2*(radius i)^(q-2)*(slope i*(b-a))^2)
    (hgap : MomentBlendGap q a b upper) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    let R := fun t => (∑ i, w i*moment q (offset i+slope i*t))-(k+ax*moment q t)
    R (θ*a+(1-θ)*b) ≤ θ*R a+(1-θ)*R b+
      (ax*upper-∑ i, w i*curvature i)*θ*(1-θ) := by
  let t := θ*a+(1-θ)*b
  have hθc := sub_nonneg.mpr hθ'
  have hR (i : Fin n) : curvature i*θ*(1-θ) ≤
      θ*moment q (offset i+slope i*a)+(1-θ)*moment q (offset i+slope i*b)-
        moment q (offset i+slope i*t) := by
    have H := moment_jensen_gap_lower hq hq₂ (hr i) (ha i) (hb i) hθ hθ'
    have h₀ : θ*(offset i+slope i*a)+(1-θ)*(offset i+slope i*b) = offset i+slope i*t := by
      dsimp [t]
      ring
    have h₁ : offset i+slope i*b-(offset i+slope i*a) = slope i*(b-a) := by ring
    rw [h₀,h₁] at H
    nlinarith only [H, mul_le_mul_of_nonneg_right (hcurv i) (mul_nonneg hθ hθc)]
  have hL (i : Fin n) : w i*moment q (offset i+slope i*t) ≤
      θ*(w i*moment q (offset i+slope i*a))+(1-θ)*(w i*moment q (offset i+slope i*b))-
        w i*curvature i*θ*(1-θ) := by
    have H := mul_le_mul_of_nonneg_left (hR i) (hw i)
    nlinarith only [H]
  have hS := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hL i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hS
  have hG := mul_le_mul_of_nonneg_left (hgap θ hθ hθ') hax
  change _ ≤ _ at hG
  change (∑ i, w i*moment q (offset i+slope i*t))-(k+ax*moment q t) ≤ _
  nlinarith only [hS,hG]

private theorem blendCap_bound {x A B θ : ℝ} {a b c : ℚ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : A ≤ a) (hb : B ≤ b)
    (hx : x ≤ θ*A+(1-θ)*B+(c:ℝ)*θ*(1-θ)) : x ≤ (blendCap a b c:ℝ) := by
  calc
    x ≤ θ*A+(1-θ)*B+(c:ℝ)*θ*(1-θ) := hx
    _ ≤ θ*(a:ℝ)+(1-θ)*(b:ℝ)+(c:ℝ)*θ*(1-θ) := by gcongr
    _ ≤ _ := blendCap_sound a b c hθ hθ'

theorem abs_biaffine_rectangle_le {a b c d x y offset sx sy t bound : ℝ}
    (h00 : |offset+sx*a+sy*c+t*a*c| ≤ bound) (h01 : |offset+sx*a+sy*d+t*a*d| ≤ bound)
    (h10 : |offset+sx*b+sy*c+t*b*c| ≤ bound) (h11 : |offset+sx*b+sy*d+t*b*d| ≤ bound)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    |offset+sx*x+sy*y+t*x*y| ≤ bound := by
  obtain ⟨θ,hθ,hθ',ex⟩ := exists_blend hxa hxb
  obtain ⟨η,hη,hη',ey⟩ := exists_blend hyc hyd
  have mix {A B t : ℝ} (h₀ : |A| ≤ bound) (h₁ : |B| ≤ bound)
      (ht : 0 ≤ t) (ht' : t ≤ 1) : |t*A+(1-t)*B| ≤ bound := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
    have H := add_le_add (mul_le_mul_of_nonneg_left h₀ ht)
      (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'))
    linarith only [H]
  have hY (z : ℝ) (hzc : |offset+sx*z+sy*c+t*z*c| ≤ bound)
      (hzd : |offset+sx*z+sy*d+t*z*d| ≤ bound) : |offset+sx*z+sy*y+t*z*y| ≤ bound := by
    rw [ey,show offset+sx*z+sy*(η*c+(1-η)*d)+t*z*(η*c+(1-η)*d) =
      η*(offset+sx*z+sy*c+t*z*c)+(1-η)*(offset+sx*z+sy*d+t*z*d) by ring]
    exact mix hzc hzd hη hη'
  rw [ex,show offset+sx*(θ*a+(1-θ)*b)+sy*y+t*(θ*a+(1-θ)*b)*y =
    θ*(offset+sx*a+sy*y+t*a*y)+(1-θ)*(offset+sx*b+sy*y+t*b*y) by ring]
  exact mix (hY a h00 h01) (hY b h10 h11) hθ hθ'

theorem abs_affine_rectangle_le {a b c d x y offset sx sy bound : ℝ}
    (h00 : |offset+sx*a+sy*c| ≤ bound) (h01 : |offset+sx*a+sy*d| ≤ bound)
    (h10 : |offset+sx*b+sy*c| ≤ bound) (h11 : |offset+sx*b+sy*d| ≤ bound)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    |offset+sx*x+sy*y| ≤ bound := by
  simpa only [zero_mul,add_zero] using abs_biaffine_rectangle_le (t:=0)
    (by simpa only [zero_mul,add_zero] using h00) (by simpa only [zero_mul,add_zero] using h01)
    (by simpa only [zero_mul,add_zero] using h10) (by simpa only [zero_mul,add_zero] using h11)
    hxa hxb hyc hyd

theorem biaffineMomentResidual_rectangle_blend {n : ℕ} {q a b c d x y k ax ay gx gy : ℝ}
    {p00 p01 p10 p11 cx cy : ℚ}
    (w offset sx sy cross radius lowerX lowerY : Fin n → ℝ)
    (hq : 1 < q) (hq₂ : q ≤ 2) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hr : ∀ i, 0 < radius i)
    (hR : ∀ i u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
      |offset i+sx i*u+sy i*v+cross i*u*v| ≤ radius i)
    (hLowerX : ∀ i v, c ≤ v → v ≤ d →
      lowerX i ≤ q*(q-1)/2*(radius i)^(q-2)*((sx i+cross i*v)*(b-a))^2)
    (hLowerY : ∀ i u, a ≤ u → u ≤ b →
      lowerY i ≤ q*(q-1)/2*(radius i)^(q-2)*((sy i+cross i*u)*(d-c))^2)
    (hUpperX : MomentBlendGap q a b gx) (hUpperY : MomentBlendGap q c d gy)
    (hcx : (cx:ℝ) = ax*gx-∑ i, w i*lowerX i) (hcy : (cy:ℝ) = ay*gy-∑ i, w i*lowerY i)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v+cross i*u*v))-
      (k+ax*moment q u+ay*moment q v)
    R a c ≤ p00 → R a d ≤ p01 → R b c ≤ p10 → R b d ≤ p11 →
    let yFirst := blendCap (blendCap p00 p01 cy) (blendCap p10 p11 cy) cx
    let xFirst := blendCap (blendCap p00 p10 cx) (blendCap p01 p11 cx) cy
    R x y ≤ (min yFirst xFirst:ℚ) := by
  let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v+cross i*u*v))-
    (k+ax*moment q u+ay*moment q v)
  dsimp only
  intro H00 H01 H10 H11
  obtain ⟨θ,hθ,hθ',ex⟩ := exists_blend ha hb
  obtain ⟨η,hη,hη',ey⟩ := exists_blend hc hd
  have hX (v : ℝ) (hv₀ : c ≤ v) (hv₁ : v ≤ d) :
      R x v ≤ θ*R a v+(1-θ)*R b v+(cx:ℝ)*θ*(1-θ) := by
    rw [hcx,ex]
    have e (i : Fin n) (t : ℝ) : offset i+sy i*v+(sx i+cross i*v)*t =
        offset i+sx i*t+sy i*v+cross i*t*v := by ring
    have H := affineMomentResidual_blend (k:=k+ay*moment q v) w (fun i => offset i+sy i*v)
      (fun i => sx i+cross i*v) radius lowerX
      hq hq₂ hw hax hr (fun i => by rw [e]; exact hR i a v le_rfl (ha.trans hb) hv₀ hv₁)
      (fun i => by rw [e]; exact hR i b v (ha.trans hb) le_rfl hv₀ hv₁)
      (fun i => hLowerX i v hv₀ hv₁) hUpperX hθ hθ'
    have eR (t : ℝ) : (∑ i, w i*moment q (offset i+sy i*v+(sx i+cross i*v)*t))-
        (k+ay*moment q v+ax*moment q t) = R t v := by
      unfold R
      simp_rw [e]
      ring
    dsimp only at H
    simpa only [eR] using H
  have hY (u : ℝ) (hu₀ : a ≤ u) (hu₁ : u ≤ b) :
      R u y ≤ η*R u c+(1-η)*R u d+(cy:ℝ)*η*(1-η) := by
    rw [hcy,ey]
    have e (i : Fin n) (t : ℝ) : offset i+sx i*u+(sy i+cross i*u)*t =
        offset i+sx i*u+sy i*t+cross i*u*t := by ring
    have H := affineMomentResidual_blend (k:=k+ax*moment q u) w (fun i => offset i+sx i*u)
      (fun i => sy i+cross i*u) radius lowerY
      hq hq₂ hw hay hr (fun i => by rw [e]; exact hR i u c hu₀ hu₁ le_rfl (hc.trans hd))
      (fun i => by rw [e]; exact hR i u d hu₀ hu₁ (hc.trans hd) le_rfl)
      (fun i => hLowerY i u hu₀ hu₁) hUpperY hη hη'
    have eR (t : ℝ) : (∑ i, w i*moment q (offset i+sx i*u+(sy i+cross i*u)*t))-
        (k+ax*moment q u+ay*moment q t) = R u t := by
      unfold R
      simp_rw [e]
    dsimp only at H
    simpa only [eR] using H
  push_cast
  apply le_min
  · exact blendCap_bound hθ hθ'
      (blendCap_bound hη hη' H00 H01 (hY a le_rfl (ha.trans hb)))
      (blendCap_bound hη hη' H10 H11 (hY b (ha.trans hb) le_rfl)) (hX y hc hd)
  · exact blendCap_bound hη hη'
      (blendCap_bound hθ hθ' H00 H10 (hX c le_rfl (hc.trans hd)))
      (blendCap_bound hθ hθ' H01 H11 (hX d (hc.trans hd) le_rfl)) (hY x ha hb)

theorem affineMomentResidual_rectangle_blend {n : ℕ} {q a b c d x y k ax ay gx gy : ℝ}
    {p00 p01 p10 p11 cx cy : ℚ}
    (w offset sx sy radius lowerX lowerY : Fin n → ℝ)
    (hq : 1 < q) (hq₂ : q ≤ 2) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hr : ∀ i, 0 < radius i)
    (hR : ∀ i u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
      |offset i+sx i*u+sy i*v| ≤ radius i)
    (hLowerX : ∀ i, lowerX i ≤ q*(q-1)/2*(radius i)^(q-2)*(sx i*(b-a))^2)
    (hLowerY : ∀ i, lowerY i ≤ q*(q-1)/2*(radius i)^(q-2)*(sy i*(d-c))^2)
    (hUpperX : MomentBlendGap q a b gx) (hUpperY : MomentBlendGap q c d gy)
    (hcx : (cx:ℝ) = ax*gx-∑ i, w i*lowerX i) (hcy : (cy:ℝ) = ay*gy-∑ i, w i*lowerY i)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v))-(k+ax*moment q u+ay*moment q v)
    R a c ≤ p00 → R a d ≤ p01 → R b c ≤ p10 → R b d ≤ p11 →
    let yFirst := blendCap (blendCap p00 p01 cy) (blendCap p10 p11 cy) cx
    let xFirst := blendCap (blendCap p00 p10 cx) (blendCap p01 p11 cx) cy
    R x y ≤ (min yFirst xFirst:ℚ) := by
  simpa only [zero_mul,add_zero] using biaffineMomentResidual_rectangle_blend
    (p00:=p00) (p01:=p01) (p10:=p10) (p11:=p11) (k:=k)
    w offset sx sy (fun _ => 0) radius lowerX lowerY hq hq₂ hw hax hay hr
    (fun i u v h₁ h₂ h₃ h₄ => by simpa only [zero_mul,add_zero] using hR i u v h₁ h₂ h₃ h₄)
    (fun i _ _ _ => by simpa only [zero_mul,add_zero] using hLowerX i)
    (fun i _ _ _ => by simpa only [zero_mul,add_zero] using hLowerY i)
    hUpperX hUpperY hcx hcy ha hb hc hd


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem momentBlendGap_rational_uniform {lo hi a b : ℚ} {q : ℝ}
    (p : CubePower lo hi) (hab : a ≤ b) (hm : |(b-a)/2| = p.base)
    (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ))
    (hq : 1 < q) (hq₂ : q ≤ 2) : MomentBlendGap q (a:ℝ) (b:ℝ) (4*p.cert.values.hi:ℚ) := by
  apply momentBlendGap_uniform hq hq₂ (by exact_mod_cast hab)
  have H := (p.contains_moment hm hlo hl hh).2
  push_cast at H ⊢
  linarith only [H]

def cornerBlendUpper (hi a b v : ℚ) : ℚ := hi*(hi-1)/2*v*(b-a)^2

theorem momentBlendGap_rational_separated {lo hi a b B : ℚ} {q : ℝ}
    (p : CubePower (2-hi) (2-lo)) (hB : 0 < B) (hm : 1/B=p.base)
    (hSep : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B)) (hhi : hi<2)
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q) (hq₂ : q ≤ 2) :
    MomentBlendGap q (a:ℝ) (b:ℝ) (cornerBlendUpper hi a b p.cert.values.hi:ℝ) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hs : ((B:ℝ)≤a ∧ (B:ℝ)≤b) ∨ ((a:ℝ)≤ -(B:ℝ) ∧ (b:ℝ)≤ -(B:ℝ)) := by
    rcases hSep with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
    · exact Or.inr ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have H := p.upper_rpow hm (sub_pos.mpr hhi) (q:=2-q) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at H
  rw [one_div, Real.inv_rpow hB'.le, ← Real.rpow_neg hB'.le, neg_sub] at H
  apply momentBlendGap_separated hq hq₂ hB' hs
  unfold cornerBlendUpper
  push_cast
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hhi₁ : (1:ℝ) < hi := hq.trans_le hh
  have hhi₀ : (0:ℝ) < hi := zero_lt_one.trans hhi₁
  gcongr

theorem momentBlendGap_cast_interval {q : ℝ} {bound a b : ℚ} {r : RatInterval}
    (ha : r.lo=a) (hb : r.hi=b) (h : MomentBlendGap q (a:ℝ) (b:ℝ) bound) :
    MomentBlendGap q (r.lo:ℝ) (r.hi:ℝ) bound := by
  rwa [ha,hb]

def cornerBlendLower {lo hi : ℚ} (p : CubePower (2-hi) (2-lo)) (a b slope : ℚ) : ℚ :=
  lo*(lo-1)/2*p.cert.values.lo*(slope*(b-a))^2

theorem cornerBlendLower_sound {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*((s:ℝ)*(b-a))^2 := by
  have hbase' : 0 < (p.base:ℝ) := by exact_mod_cast hbase
  have hb : 0 < (1/(p.base:ℝ)) := by positivity
  have hP := (PowerIntervalCertificate.sound p.valid (sub_pos.mpr hhi) (q:=2-q)
    (by push_cast; linarith) (by push_cast; linarith)).1
  rw [show q-2 = -(2-q) by ring, Real.rpow_neg hb.le,one_div, Real.inv_rpow hbase'.le, inv_inv]
  unfold cornerBlendLower
  push_cast
  have hlo₁ : (1:ℝ) ≤ lo := by exact_mod_cast hlo
  have hlo₀ : 0 ≤ (lo:ℝ) := zero_le_one.trans hlo₁
  have hq₀ : 0 ≤ q := hlo₀.trans hl
  calc
    _ ≤ (lo:ℝ)*((lo:ℝ)-1)/2*(p.base:ℝ)^(2-q)*((s:ℝ)*((b:ℝ)-(a:ℝ)))^2 := by gcongr
    _ ≤ _ := by gcongr

def CornerBlendRadii.Valid {lo hi : ℚ} (p : Fin 4 → CubePower (2-hi) (2-lo))
    (f : CornerChart) (r : RayRectangle) : Prop :=
  ∀ i, 0 < (p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.lo+f.vertical i*r.vertical.lo| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.lo+f.vertical i*r.vertical.hi| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.hi+f.vertical i*r.vertical.lo| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.hi+f.vertical i*r.vertical.hi| ≤ 1/(p i).base

instance {lo hi : ℚ} (p : Fin 4 → CubePower (2-hi) (2-lo)) (f : CornerChart) (r : RayRectangle) :
    Decidable (CornerBlendRadii.Valid p f r) := by
  unfold CornerBlendRadii.Valid
  infer_instance

def cornerSharpMargin {lo hi : ℚ} (f : CornerChart) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem cornerCheck_sharp {lo hi : ℚ} {q : ℝ} {f : CornerChart} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches f r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches f r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches f r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches f r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : CornerBlendRadii.Valid rad f r)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => cornerSharpMargin f r c00 c01 c10 c11 rad gx gy p ≤ 0)) :
    CornerCheck f ps q r := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hR (i : Fin 4) (u v : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ))
      (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.offsets i:ℝ)+(f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v| ≤ 1/(rad i).base := by
    obtain ⟨_,h00,h01,h10,h11⟩ := hr i
    exact abs_affine_rectangle_le (by exact_mod_cast h00) (by exact_mod_cast h01)
      (by exact_mod_cast h10) (by exact_mod_cast h11) hu₀ hu₁ hv₀ hv₁
  have H := affineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.offsets i:ℝ)) (fun i => (f.horizontal i:ℝ)) (fun i => (f.vertical i:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad hR (fun i => cornerBlendLower_sound (rad i) (hr i).1 hlo hhi hl hh)
    (fun i => cornerBlendLower_sound (rad i) (hr i).1 hlo hhi hl hh)
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (c00.sound f p m00 hn hpos hl hh) (c01.sound f p m01 hn hpos hl hh)
    (c10.sound f p m10 hn hpos hl hh) (c11.sound f p m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerBilinear where
  affine : CornerChart
  mixed : ℚ

def CornerBilinear.at (f : CornerBilinear) (x y : ℚ) : CornerChart :=
  ⟨fun i => f.affine.offsets i+f.mixed*x*y, f.affine.horizontal, f.affine.vertical⟩

noncomputable def CornerBilinear.residual (f : CornerBilinear) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ)*moment q ((f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+
    (f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y))-
    ((p.constant:ℝ)+(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y)

theorem CornerBilinear.residual_at (f : CornerBilinear) (p : CornerProfile) (q : ℝ) (x y : ℚ) :
    (f.at x y).residual p q (x:ℝ) (y:ℝ) = f.residual p q x y := by
  unfold CornerChart.residual CornerBilinear.residual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [CornerBilinear.at]
  push_cast
  congr 2 <;> ring

def segmentMinAbs (u v : ℚ) : ℚ :=
  if 0≤u ∧ 0≤v then min u v else if u≤0 ∧ v≤0 then min (-u) (-v) else 0

theorem segmentMinAbs_nonneg (u v : ℚ) : 0≤segmentMinAbs u v := by
  unfold segmentMinAbs
  split
  · rename_i h
    exact le_min h.1 h.2
  · split
    · rename_i h
      exact le_min (neg_nonneg.mpr h.1) (neg_nonneg.mpr h.2)
    · exact le_rfl

theorem segmentMinAbs_le {a b u v : ℚ} {z : ℝ} (ha : (a:ℝ)≤z) (hb : z≤(b:ℝ)) :
    (segmentMinAbs (u+v*a) (u+v*b):ℝ) ≤ |(u:ℝ)+(v:ℝ)*z| := by
  obtain ⟨θ,hθ,hθ',hZ⟩ := exists_blend ha hb
  have hP : 0≤1-θ := sub_nonneg.mpr hθ'
  have E : (u:ℝ)+(v:ℝ)*z = θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b) := by rw [hZ]; ring
  rw [E]
  unfold segmentMinAbs
  split
  · rename_i h
    push_cast
    refine le_trans ?_ (le_abs_self _)
    have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hθ)
      (mul_le_mul_of_nonneg_left (min_le_right ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hP)
    nlinarith only [H]
  · split
    · push_cast
      refine le_trans ?_ (neg_le_abs _)
      have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hθ)
        (mul_le_mul_of_nonneg_left (min_le_right (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hP)
      nlinarith only [H]
    · exact_mod_cast abs_nonneg (θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b))

def CornerBilinear.radiiValid {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) : Prop :=
  let inside := fun (x y : ℚ) i =>
    |(f.at x y).offsets i+f.affine.horizontal i*x+f.affine.vertical i*y| ≤ 1/(rad i).base
  ∀ i, 0 < (rad i).base ∧ inside r.horizontal.lo r.vertical.lo i ∧
    inside r.horizontal.lo r.vertical.hi i ∧ inside r.horizontal.hi r.vertical.lo i ∧ inside r.horizontal.hi r.vertical.hi i

instance {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle) (rad : Fin 4 → CubePower (2-hi) (2-lo)) :
    Decidable (f.radiiValid r rad) := by
  unfold CornerBilinear.radiiValid
  infer_instance

theorem CornerBilinear.radiiValid_sound {lo hi : ℚ} {f : CornerBilinear} {r : RayRectangle}
    {rad : Fin 4 → CubePower (2-hi) (2-lo)} (H : f.radiiValid r rad) (i : Fin 4) {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+(f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y| ≤ 1/(rad i).base := by
  obtain ⟨_,h00,h01,h10,h11⟩ := H i
  simp only [CornerBilinear.at] at h00 h01 h10 h11
  have rearrange (a b : ℚ) (h : |f.affine.offsets i+f.mixed*a*b+f.affine.horizontal i*a+
      f.affine.vertical i*b| ≤ 1/(rad i).base) :
      |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b| ≤ 1/(rad i).base := by
    rw [show (f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b =
      (f.affine.offsets i:ℝ)+(f.mixed:ℝ)*a*b+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b by ring]
    exact_mod_cast h
  exact abs_biaffine_rectangle_le (rearrange _ _ h00) (rearrange _ _ h01)
    (rearrange _ _ h10) (rearrange _ _ h11) hx.1 hx.2 hy.1 hy.2

def CornerBilinear.horizontalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.horizontal i+f.mixed*r.vertical.lo) (f.affine.horizontal i+f.mixed*r.vertical.hi)

def CornerBilinear.verticalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.vertical i+f.mixed*r.horizontal.lo) (f.affine.vertical i+f.mixed*r.horizontal.hi)

theorem cornerBlendLower_of_abs {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q t : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (ht : |(s:ℝ)|≤|t|) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*(t*(b-a))^2 := by
  refine (cornerBlendLower_sound p hbase hlo hhi hl hh).trans ?_
  have h : 1 ≤ q := (show (1:ℝ) ≤ lo by exact_mod_cast hlo).trans hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ht) (sq_nonneg _)

def CornerBilinear.margin {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem CornerBilinear.check {lo hi : ℚ} {q : ℝ} {f : CornerBilinear} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches (f.at r.horizontal.lo r.vertical.lo) r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches (f.at r.horizontal.lo r.vertical.hi) r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches (f.at r.horizontal.hi r.vertical.lo) r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches (f.at r.horizontal.hi r.vertical.hi) r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : f.radiiValid r rad)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => f.margin r c00 c01 c10 c11 rad gx gy p ≤ 0))
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ps.Forall (fun p => f.residual p q x y ≤ 0) := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hrX (i : Fin 4) (v : ℝ) (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.horizontalMin r i:ℝ)| ≤ |(f.affine.horizontal i:ℝ)+(f.mixed:ℝ)*v| := by
    unfold CornerBilinear.horizontalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hv₀ hv₁
  have hrY (i : Fin 4) (u : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ)) :
      |(f.verticalMin r i:ℝ)| ≤ |(f.affine.vertical i:ℝ)+(f.mixed:ℝ)*u| := by
    unfold CornerBilinear.verticalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hu₀ hu₁
  have H := biaffineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.affine.offsets i:ℝ))
    (fun i => (f.affine.horizontal i:ℝ)) (fun i => (f.affine.vertical i:ℝ)) (fun _ => (f.mixed:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad (fun i _ _ ha hb hc hd => CornerBilinear.radiiValid_sound hr i ⟨ha,hb⟩ ⟨hc,hd⟩)
    (fun i v ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrX i v ha hb))
    (fun i u ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrY i u ha hb))
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (by simpa only [f.residual_at,CornerBilinear.residual] using c00.sound _ _ m00 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c01.sound _ _ m01 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c10.sound _ _ m10 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c11.sound _ _ m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)

def cornerBilinearOf (main : Fin 3) (shift : Fin 3 → ℚ) (cross : ℚ) : CornerBilinear :=
  ⟨cornerChartOf main shift,-cross/2⟩

theorem rayBudget_of_bilinear_corner {main : Fin 3} {shift : Fin 3 → ℚ} {cross : ℚ}
    {w : Fin 4 → ℚ} {a : Fin 3 → ℚ} {q x y : ℝ}
    (h : (cornerBilinearOf main shift cross).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y)
      (cornerShift main shift x y+(cross:ℝ)*x*y) := by
  let f := cornerChartOf main shift
  have hx (i : Fin 4) : (f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+((-cross/2:ℚ):ℝ)*x*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i-
        (cornerShift main shift x y+(cross:ℝ)*x*y))/2 := by
    fin_cases main <;> fin_cases i <;> simp [f,cornerChartOf,cornerShift,chartHorizontal,chartVertical,
      signCenters,rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ,chartHorizontal,chartVertical,rayPoint,moment,
      Matrix.cons_val_two] <;> ring
  change (∑ i,(w i:ℝ)*moment q ((f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+
    ((-cross/2:ℚ):ℝ)*x*y))-((a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y) ≤ 0 at h
  simp_rw [hx] at h
  rw [hy] at h
  exact sub_nonpos.mp h

def AdaptiveCornerCheck (main : Fin 3) (profiles : List RayProfile) (q : ℝ) (r : RayRectangle) : Prop :=
  ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h)

theorem adaptiveCornerCheck_of_bilinear {main : Fin 3} {profiles : List RayProfile}
    {q : ℝ} {r : RayRectangle} {shift : Fin 3 → ℚ} {cross : ℚ}
    (valid : ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
      (profiles.map (fun p => cornerProfileOf main p.weights p.coefficients)).Forall
        (fun p => (cornerBilinearOf main shift cross).residual p q x y ≤ 0)) :
    AdaptiveCornerCheck main profiles q r := by
  intro x y hx hy
  refine ⟨cornerShift main shift x y+(cross:ℝ)*x*y,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hmem
  have hm : cornerProfileOf main p.weights p.coefficients ∈
      profiles.map (fun p => cornerProfileOf main p.weights p.coefficients) := List.mem_map_of_mem hmem
  have h := List.forall_iff_forall_mem.mp (valid x y hx hy) _ hm
  exact rayBudget_of_bilinear_corner h

theorem adaptiveCornerCheck_split {main : Fin 3} {profiles : List RayProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : AdaptiveCornerCheck main profiles q (rect.half axis false))
    (h1 : AdaptiveCornerCheck main profiles q (rect.half axis true)) :
    AdaptiveCornerCheck main profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RayProfile.omittedBeta (p : RayProfile) (j : Fin 3) : ℚ :=
  (p.coefficients j-p.weights (![2,1,0] j))/p.weights 3

def RayProfile.OmittedCoherent (p : RayProfile) : Prop :=
  0 ≤ p.weights 3 ∧ ∀ j,
    p.coefficients j = p.weights (![2,1,0] j)+p.weights 3*p.omittedBeta j

instance (p : RayProfile) : Decidable p.OmittedCoherent := by
  unfold RayProfile.OmittedCoherent
  infer_instance

def omittedCornerArgs {R : Type*} [Sub R] (x : Fin 3 → R) : Fin 4 → R :=
  ![x 0,x 1,x 2,x 2-x 0-x 1]

def omittedCornerCenter (r : RayRectangle) (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (rayPoint main ((r.horizontal.lo+r.horizontal.hi)/2) ((r.vertical.lo+r.vertical.hi)/2))

def omittedCornerX (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,1,0],![1,0,0],![1,0,0]] main)

def omittedCornerY (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,0,1],![0,0,1],![0,1,0]] main)

def RayProfile.omittedWeights (p : RayProfile) : Fin 4 → ℚ :=
  ![-p.omittedBeta 0,-p.omittedBeta 1,-p.omittedBeta 2,1]

def omittedCornerPowerRows (r : RayRectangle) (main : Fin 3)
    (data : Fin 4 → PackedPowerRow) (i : Fin 4) : PowerRowCertificate :=
  let c := omittedCornerCenter r main i
  let range := affineArgumentInterval c (omittedCornerX main i) (omittedCornerY main i)
    r.horizontal.radius r.vertical.radius
  ⟨powerIntervalFromScaled |c| (data i).center,
    powerIntervalFromScaled |range.lo| (data i).left,
    powerIntervalFromScaled |range.hi| (data i).right⟩

def OmittedCornerValid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (data : Fin 4 → PackedPowerRow) (profiles : List RayProfile) : Prop :=
  let c := omittedCornerCenter r main
  let u := omittedCornerX main
  let v := omittedCornerY main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  let powers := omittedCornerPowerRows r main data
  (∀ i,(powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => p.weights 3 = 0 ∨
      affinePowerBound p.omittedWeights u v (fun i => (powers i).center.values)
        (fun i => (powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (data : Fin 4 → PackedPowerRow)
    (profiles : List RayProfile) : Decidable (OmittedCornerValid r main lo hi data profiles) := by
  unfold OmittedCornerValid
  infer_instance

theorem omittedCornerArgs_affine (r : RayRectangle) (main : Fin 3) (x y : ℝ) (i : Fin 4) :
    omittedCornerArgs (rayPoint main x y) i =
      (omittedCornerCenter r main i:ℝ)+(omittedCornerX main i:ℝ)*
        (x-((r.horizontal.lo+r.horizontal.hi)/2:ℚ))+(omittedCornerY main i:ℝ)*
        (y-((r.vertical.lo+r.vertical.hi)/2:ℚ)) := by
  fin_cases main <;> fin_cases i <;> simp [omittedCornerCenter,omittedCornerX,omittedCornerY,
    omittedCornerArgs, rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem omittedCorner_budget {q : ℝ} {p : RayProfile} (hp : p.OmittedCoherent)
    (x : Fin 3 → ℝ) (h : p.weights 3 = 0 ∨
      moment q (x 2-x 0-x 1) - (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)) ≤ 0) :
    RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      x (x 0+x 1-x 2) := by
  have hRow (i : Fin 4) : (signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2))/2 =
      (![x 2,-x 1,-x 0,x 2-x 0-x 1] : Fin 4 → ℝ) i := by
    fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hCoeffs (j : Fin 3) : (p.coefficients j:ℝ) =
      (p.weights (![2,1,0] j):ℝ)+(p.weights 3:ℝ)*(p.omittedBeta j:ℝ) := by
    exact_mod_cast hp.2 j
  have hE : (p.weights 3:ℝ)*(moment q (x 2-x 0-x 1)-
      (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)))≤0 := by
    rcases h with h₀ | h₁
    · simp [h₀]
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp.1) h₁
  unfold RayBudget
  simp_rw [hRow,hCoeffs]
  rw [Fin.sum_univ_four,Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hE
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,moment_even] at ⊢
  nlinarith only [hE]

theorem omittedCorner_centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-((r.lo+r.hi)/2:ℚ)| ≤ (r.radius:ℝ) := by
  unfold RatInterval.radius
  push_cast
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem adaptiveCornerCheck_omitted {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {lo hi : ℚ} {q : ℝ} (data : Fin 4 → PackedPowerRow) (hlo : 1<lo)
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (hm : ps.Forall RayProfile.OmittedCoherent)
    (H : OmittedCornerValid r main lo hi data ps) : AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let R := rayPoint main x y
  refine ⟨R 0+R 1-R 2,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  obtain ⟨valid,check⟩ := H
  rcases List.forall_iff_forall_mem.mp check p hp with h₀ | h₁
  · exact Or.inl h₀
  · right
    have HB := affinePowerSum_nonpos_of_certificate p.omittedWeights (omittedCornerCenter r main)
      (omittedCornerX main) (omittedCornerY main) (omittedCornerPowerRows r main data)
      hlo hl hh valid h₁ (omittedCorner_centered hx) (omittedCorner_centered hy)
    unfold affinePowerSum at HB
    simp_rw [← omittedCornerArgs_affine] at HB
    rw [Fin.sum_univ_four] at HB
    rw [Fin.sum_univ_three]
    simp only [RayProfile.omittedWeights,omittedCornerArgs,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Rat.cast_neg,Rat.cast_one,one_mul] at HB
    linarith only [HB]


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11001010Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3883027647/8388608000:ℚ), (1564553393/4194304000:ℚ), (1376473567/8388608000:ℚ)]⟩,
  ⟨![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)]⟩,
  ⟨![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3883027557/8388608000:ℚ), (397823029/1048576000:ℚ), (1322996211/8388608000:ℚ)]⟩,
  ⟨![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)],![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)],![(3945336203/8388608000:ℚ), (3186223767/8388608000:ℚ), (125704803/838860800:ℚ)]⟩,
  ⟨![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(3962718843/8388608000:ℚ), (19058847/52428800:ℚ), (1376473637/8388608000:ℚ)]⟩,
  ⟨![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)]⟩,
  ⟨![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3976297371/8388608000:ℚ), (609892141/1677721600:ℚ), (340712481/2097152000:ℚ)]⟩,
  ⟨![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3971115041/8388608000:ℚ), (3160304939/8388608000:ℚ), (62859401/419430400:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (9538879/33554432:ℚ) (1362103752918,1362103752940) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (24015553/33554432:ℚ) (5885354486115,5885354486139) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (43093311/33554432:ℚ) (14866953429367,14866953429410) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7475181/33554432:ℚ) (925552996285,925552996303) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (9302035/33554432:ℚ) (1308890744289,1308890744310) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (57806829/33554432:ℚ) (23681789200418,23681789200558) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (9776241/16777216:ℚ) (4248642805694,4248642805722) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (7000975/16777216:ℚ) (2502703858770,2502703858796) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (1387633/16777216:ℚ) (192470789480,192470789488) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (18164849/16777216:ℚ) (11342272083776,11342272083789) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-1624995/8388608:ℚ), (1093749/8388608:ℚ), (-12788869/16777216:ℚ)]

private def mixed_000 : ℚ := (-2512417/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (3964751/8388608:ℚ) (3048849185483,3048849185511) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (229553/8388608:ℚ) (33343380175,33343380180) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (12353359/8388608:ℚ) (18468198289607,18468198289686) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (7651763/16777216:ℚ) (2881334929422,2881334929449) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9125453/16777216:ℚ) (3809185810975,3809185811002) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (24428979/16777216:ℚ) (18140229271865,18140229271941) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (2795911/4194304:ℚ) (5258115897528,5258115897554) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (698759/4194304:ℚ) (583945330945,583945330959) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1398393/4194304:ℚ) (1753574764668,1753574764691) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (4893063/4194304:ℚ) (12766361017410,12766361017434) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(3200385/8388608:ℚ), (662423/4194304:ℚ), (-6326917/8388608:ℚ)]

private def mixed_0010 : ℚ := (1320061/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw35 := cornerPower qLo qHi (18735517/33554432:ℚ) (3970736042056,3970736042084) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1958301/33554432:ℚ) (110754559078,110754559084) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (6430307/33554432:ℚ) (729055490688,729055490704) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (43901341/33554432:ℚ) (15311203753329,15311203753376) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (25498119/33554432:ℚ) (6471520049064,6471520049086) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8056313/33554432:ℚ) (1042163218368,1042163218387) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (332295/33554432:ℚ) (6658506256,6658506260) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (33886727/33554432:ℚ) (10157415431830,10157415431834) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-1751333/4194304:ℚ), (-721559/4194304:ℚ), (-3666635/4194304:ℚ)]

private def mixed_00110 : ℚ := (-767281/524288:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw49 := cornerPower qLo qHi (23868059/33554432:ℚ) (5828168200592,5828168200616) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (1297765/33554432:ℚ) (57697253763,57697253768) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (40645275/33554432:ℚ) (13550778757861,13550778757892) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw49,pw50,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (3321777/4194304:ℚ) (6909713657185,6909713657205) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (176049/4194304:ℚ) (65684800511,65684800517) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (872527/4194304:ℚ) (830317397989,830317398006) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4370353/4194304:ℚ) (10673382195455,10673382195463) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw52,pw53,pw54,pw55]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2413761/4194304:ℚ), (-789/262144:ℚ), (-1750491/2097152:ℚ)]

private def mixed_001110 : ℚ := (462807/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw59] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def pw60 := cornerPower qLo qHi (31889959/33554432:ℚ) (9225263472203,9225263472211) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (1664473/33554432:ℚ) (85597088891,85597088897) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw60,pw61,pw61,pw60]⟩

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(-68673/131072:ℚ), (-1121439/4194304:ℚ), (-15112743/16777216:ℚ)]

private def mixed_001111 : ℚ := (-3685683/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 2 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw44,pw47,pw63] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw64 := cornerPower qLo qHi (3635787/8388608:ℚ) (2657747015831,2657747015858) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (8947125/8388608:ℚ) (11075639553674,11075639553684) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (7830091/8388608:ℚ) (8965469202542,8965469202552) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw64,pw65,pw64,pw66]⟩

private def pw67 := cornerPower qLo qHi (12283899/16777216:ℚ) (6101294346658,6101294346682) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (12881925/16777216:ℚ) (6578740898447,6578740898468) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (3895291/16777216:ℚ) (988208305252,988208305271) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw67,pw68,pw69,pw67]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-1624995/8388608:ℚ), (3362245/8388608:ℚ), (-12788869/16777216:ℚ)]

private def mixed_0100 : ℚ := (-11047/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw71,pw46,pw59] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw72 := cornerPower qLo qHi (9993719/16777216:ℚ) (4399414777855,4399414777883) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (23560713/16777216:ℚ) (17129003377616,17129003377681) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw72,pw73,pw72,pw72]⟩

private def pw74 := cornerPower qLo qHi (919935/1048576:ℚ) (8126552394482,8126552394497) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1177217/1048576:ℚ) (12013093162278,12013093162296) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (395647/1048576:ℚ) (2133526274997,2133526275022) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw74,pw75,pw76,pw76]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-1105105/4194304:ℚ), (2046327/4194304:ℚ), (-6759639/8388608:ℚ)]

private def mixed_0101 : ℚ := (71771/524288:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw78,pw79,pw80] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw81 := cornerPower qLo qHi (10925249/16777216:ℚ) (5066868469973,5066868469999) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (10046271/16777216:ℚ) (4436138185126,4436138185153) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (2536641/16777216:ℚ) (500726134110,500726134123) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (15119553/16777216:ℚ) (8479883731837,8479883731849) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (27569065/33554432:ℚ) (7324172270715,7324172270734) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (14373975/33554432:ℚ) (2608912965206,2608912965233) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (2403241/33554432:ℚ) (153212117955,153212117962) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw85,pw86,pw87,pw85]⟩

private def gap7Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-1751333/4194304:ℚ), (587607/1048576:ℚ), (-3666635/4194304:ℚ)]

private def mixed_011000 : ℚ := (113535/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt16 pt8 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw79,pw89,pw71] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw90 := cornerPower qLo qHi (3721733/4194304:ℚ) (8274031329762,8274031329776) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (2569723/4194304:ℚ) (4600042392288,4600042392315) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (576005/4194304:ℚ) (429924303003,429924303015) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (2673157/4194304:ℚ) (4896944329508,4896944329535) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw90,pw91,pw92,pw93]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011001 : Fin 3 → ℚ := ![(-509191/1048576:ℚ), (1251003/2097152:ℚ), (-7409059/8388608:ℚ)]

private def mixed_011001 : ℚ := (512501/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt13 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw45,pw44,pw77] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw94 := cornerPower qLo qHi (14566377/16777216:ℚ) (7993435345957,7993435345972) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (2210839/16777216:ℚ) (402693853660,402693853672) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (113687/16777216:ℚ) (3649235820,3649235823) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (16663529/16777216:ℚ) (9892811672408,9892811672411) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (30498605/33554432:ℚ) (8595511737322,8595511737334) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (11444435/33554432:ℚ) (1817925139673,1817925139697) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1138477/33554432:ℚ) (46883009096,46883009101) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (26304301/33554432:ℚ) (6798808515624,6798808515644) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw103.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(-1537483/2097152:ℚ), (883387/1048576:ℚ), (-15990173/16777216:ℚ)]

private def mixed_0110100 : ℚ := (705095/524288:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw46,pw104,pw105] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw106 := cornerPower qLo qHi (29676625/33554432:ℚ) (8231242914359,8231242914373) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (8072111/33554432:ℚ) (1045404146928,1045404146946) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (316497/33554432:ℚ) (6163794976,6163794979) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw106,pw107,pw108,pw106]⟩

private def pw109 := cornerPower qLo qHi (3830117/4194304:ℚ) (8659176959676,8659176959688) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (364187/4194304:ℚ) (207884967828,207884967837) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (102043/4194304:ℚ) (27673619870,27673619874) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (4092261/4194304:ℚ) (9617148498682,9617148498687) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw102,pw3,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (31468275/33554432:ℚ) (9032668502820,9032668502830) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (6280461/33554432:ℚ) (702312302929,702312302944) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (10995/33554432:ℚ) (29999327,29999330) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (29371123/33554432:ℚ) (8097345407528,8097345407543) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw102,pw43,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw118.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw102.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw102 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(-229803/524288:ℚ), (986345/2097152:ℚ), (-7685951/8388608:ℚ)]

private def mixed_011010100 : ℚ := (-70867/32768:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw44,pw119,pw120] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def pw121 := cornerPower qLo qHi (15583749/16777216:ℚ) (8896213539946,8896213539956) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2242043/16777216:ℚ) (411739358293,411739358304) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (144891/16777216:ℚ) (5359780272,5359780275) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw102,pw102,![pw121,pw122,pw123,pw121]⟩

private def pw124 := cornerPower qLo qHi (32814311/33554432:ℚ) (9652662007790,9652662007795) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2837273/33554432:ℚ) (199331041706,199331041714) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (740121/33554432:ℚ) (23691543702,23691543706) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (30717159/33554432:ℚ) (8693343057348,8693343057360) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw102,![pw124,pw125,pw126,pw127]⟩

private def gap12Cap : ℚ := 4*(pw117.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw117 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw117.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw117 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010 : Fin 3 → ℚ := ![(-200447/1048576:ℚ), (1941/16384:ℚ), (-15112743/16777216:ℚ)]

private def mixed_0110101010 : ℚ := (-198895/32768:ℚ)

private def form_0110101010 : CornerBilinear := cornerBilinearOf 2 shift_0110101010 mixed_0110101010

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010) (cross:=mixed_0110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010) (ps:=profiles) box_0110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt11 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw89,pw118,pw120] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def pw128 := cornerPower qLo qHi (33319087/33554432:ℚ) (9889061733589,9889061733593) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (4429649/33554432:ℚ) (403845047765,403845047777) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (235345/33554432:ℚ) (3854069870,3854069874) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (29124783/33554432:ℚ) (7989969183067,7989969183082) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw128,pw129,pw130,pw131]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw118.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011 : Fin 3 → ℚ := ![(-197119/524288:ℚ), (67975/131072:ℚ), (-15532319/16777216:ℚ)]

private def mixed_0110101011 : ℚ := (-203999/65536:ℚ)

private def form_0110101011 : CornerBilinear := cornerBilinearOf 2 shift_0110101011 mixed_0110101011

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011) (cross:=mixed_0110101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011) (ps:=profiles) box_0110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw57,pw119,pw80] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw132 := cornerPower qLo qHi (32061855/33554432:ℚ) (9304202763334,9304202763341) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (9881185/33554432:ℚ) (1440385182116,1440385182138) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (604575/33554432:ℚ) (17192948974,17192948978) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (25770399/33554432:ℚ) (6581391584471,6581391584492) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw102,pw15,![pw132,pw133,pw134,pw135]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw103.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010110 : Fin 3 → ℚ := ![(-485737/524288:ℚ), (432993/524288:ℚ), (-16117529/16777216:ℚ)]

private def mixed_011010110 : ℚ := (14275/8192:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw58,pw118,pw77] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private def box_0110101110 : RayRectangle := box_011010111.half false false

private def pw136 := cornerPower qLo qHi (16224639/16777216:ℚ) (9483026249155,9483026249161) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (2649729/16777216:ℚ) (536566227254,536566227267) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (28289/16777216:ℚ) (402473084,402473087) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (14651775/16777216:ℚ) (8067838623568,8067838623582) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw117,pw43,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (16440509/16777216:ℚ) (9683781484241,9683781484246) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (4531011/16777216:ℚ) (1255768381415,1255768381436) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (187581/16777216:ℚ) (8070426154,8070426158) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (12770493/16777216:ℚ) (6488772614631,6488772614653) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw117,pw15,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw119.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101110 : Fin 3 → ℚ := ![(-618555/524288:ℚ), (456813/524288:ℚ), (-16383165/16777216:ℚ)]

private def mixed_0110101110 : ℚ := (10115/4096:ℚ)

private def form_0110101110 : CornerBilinear := cornerBilinearOf 2 shift_0110101110 mixed_0110101110

private theorem check_0110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101110) (cross:=mixed_0110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101110) (ps:=profiles) box_0110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw19,pw119,pw77] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0110101111 : RayRectangle := box_011010111.half false true

private theorem check_0110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101111 :=
  adaptiveCornerCheck_omitted (r:=box_0110101111) (main:=2) ![⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8451144436577,8451144436606),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_split box_011010111 false check_0110101110 check_0110101111

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw145 := cornerPower qLo qHi (16259639/16777216:ℚ) (9515470129696,9515470129702) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (8906185/16777216:ℚ) (3665140621198,3665140621226) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1579575/16777216:ℚ) (236343544576,236343544585) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (9968183/16777216:ℚ) (4381610890801,4381610890828) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw43,pw7,![pw145,pw146,pw147,pw148]⟩

private def shift_0110110 : Fin 3 → ℚ := ![(-508257/1048576:ℚ), (2357757/4194304:ℚ), (-7407191/8388608:ℚ)]

private def mixed_0110110 : ℚ := (92063/262144:ℚ)

private def form_0110110 : CornerBilinear := cornerBilinearOf 2 shift_0110110 mixed_0110110

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110) (cross:=mixed_0110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110) (ps:=profiles) box_0110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt20 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw79,pw89,pw88] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted (r:=box_0110111) (main:=2) ![⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def pw149 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (26993133/33554432:ℚ) (7083149971750,7083149971769) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (31727123/33554432:ℚ) (9150713980390,9150713980398) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (10215917/33554432:ℚ) (1518484622116,1518484622139) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (18604525/33554432:ℚ) (3926824445324,3926824445352) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw7,pw149,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (32085341/33554432:ℚ) (9315007435555,9315007435562) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (26634915/33554432:ℚ) (6934745341100,6934745341120) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (6919517/33554432:ℚ) (818902593275,818902593291) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (15308125/33554432:ℚ) (2882707462466,2882707462493) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw149,![pw154,pw155,pw156,pw157]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011100 : Fin 3 → ℚ := ![(-619739/2097152:ℚ), (1996685/4194304:ℚ), (-3451869/4194304:ℚ)]

private def mixed_011100 : ℚ := (56929/524288:ℚ)

private def form_011100 : CornerBilinear := cornerBilinearOf 2 shift_011100 mixed_011100

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100) (cross:=mixed_011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100) (ps:=profiles) box_011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt31 pt18 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw62,pw19,pw70] (by decide +kernel) (gx:=gap3Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=2) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=2) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw158 := cornerPower qLo qHi (19244095/33554432:ℚ) (4142924331440,4142924331468) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (22698945/33554432:ℚ) (5382224119167,5382224119193) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (44409919/33554432:ℚ) (15593285373168,15593285373217) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw158,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (26174435/33554432:ℚ) (6745684304221,6745684304242) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (9397219/33554432:ℚ) (1330182152024,1330182152045) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (15768605/33554432:ℚ) (3021350152533,3021350152560) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (34563043/33554432:ℚ) (10480594411898,10480594411904) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(520579/4194304:ℚ), (662423/4194304:ℚ), (-6326917/8388608:ℚ)]

private def mixed_10000 : ℚ := (66711/1048576:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw17,pw31,pw165] (by decide +kernel) (gx:=gap7Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw166 := cornerPower qLo qHi (23196951/33554432:ℚ) (5570580034345,5570580034370) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (27134697/33554432:ℚ) (7142117121030,7142117121049) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (39974167/33554432:ℚ) (13197873318084,13197873318111) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw166,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (30471279/33554432:ℚ) (8583308558385,8583308558397) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (13694063/33554432:ℚ) (2416043485919,2416043485945) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (19860369/33554432:ℚ) (4355167416510,4355167416537) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw169,pw170,pw171,pw169]⟩

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-6977/65536:ℚ), (112641/524288:ℚ), (-11686727/16777216:ℚ)]

private def mixed_10001 : ℚ := (-85997/524288:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw18,pw56,pw172] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw173 := cornerPower qLo qHi (30353971/33554432:ℚ) (8530994174477,8530994174489) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (5188147/33554432:ℚ) (518813509544,518813509558) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (11589069/33554432:ℚ) (1854473726704,1854473726728) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw173,pw174,pw175,pw173]⟩

private def pw176 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw177 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(441941/4194304:ℚ), (-789/262144:ℚ), (-1750491/2097152:ℚ)]

private def mixed_100100 : ℚ := (107/4096:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw176,pw16,pw177] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw178 := cornerPower qLo qHi (14681399/16777216:ℚ) (8093708021951,8093708021965) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1335/16777216:ℚ) (3183173,3183176) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (2095817/16777216:ℚ) (369996754159,369996754171) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (16778551/16777216:ℚ) (10001261218894,10001261218897) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (14125073/16777216:ℚ) (7613021009136,7613021009153) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1542161/16777216:ℚ) (227532498695,227532498704) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (4749295/16777216:ℚ) (1352996630360,1352996630382) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (16222225/16777216:ℚ) (9480790056238,9480790056245) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (30750647/33554432:ℚ) (8708369369727,8708369369738) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (1390519/33554432:ℚ) (64368545727,64368545732) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (6998089/33554432:ℚ) (833689624446,833689624463) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw186,pw187,pw188,pw186]⟩

private def pw189 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(124673/262144:ℚ), (-345715/1048576:ℚ), (-3843541/4194304:ℚ)]

private def mixed_10010100 : ℚ := (288081/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw104,pw19,pw189] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw190 := cornerPower qLo qHi (7717065/8388608:ℚ) (8761219030505,8761219030515) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (147255/8388608:ℚ) (16497129055,16497129058) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (671543/8388608:ℚ) (182769887852,182769887860) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (8241353/8388608:ℚ) (9723205065616,9723205065621) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw102,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (29832165/33554432:ℚ) (8299724964442,8299724964456) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (472037/33554432:ℚ) (11614697087,11614697091) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (5819419/33554432:ℚ) (622370735846,622370735861) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (31929317/33554432:ℚ) (9243315813880,9243315813888) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw102,pw43,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (15723579/16777216:ℚ) (9023063243580,9023063243589) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (5061/16777216:ℚ) (26312708,26312711) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (2102213/16777216:ℚ) (371788016988,371788016999) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw102,pw102,![pw198,pw199,pw200,pw198]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(360147/1048576:ℚ), (-228443/524288:ℚ), (-7798253/8388608:ℚ)]

private def mixed_1001010100 : ℚ := (-109531/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw119,pw57,pw105] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw201 := cornerPower qLo qHi (7807237/8388608:ℚ) (8924029524479,8924029524489) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (57083/8388608:ℚ) (3673635278,3673635281) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (843515/8388608:ℚ) (262328829219,262328829229) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (8069381/8388608:ℚ) (9403594446501,9403594446508) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw117,pw102,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (8104705/8388608:ℚ) (9468922225475,9468922225482) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (283903/8388608:ℚ) (46696149696,46696149701) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (546047/8388608:ℚ) (131675686041,131675686047) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (7842561/8388608:ℚ) (8988110111615,8988110111624) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw117,pw3,![pw205,pw206,pw207,pw208]⟩

private def gap18Cap : ℚ := 4*(pw144.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw144 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(-4573/524288:ℚ), (26877/1048576:ℚ), (-15112743/16777216:ℚ)]

private def mixed_10010101010 : ℚ := (-168173/32768:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt11 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw118,pw103,pw120] (by decide +kernel) (gx:=gap18Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw209 := cornerPower qLo qHi (33040249/33554432:ℚ) (9758213644025,9758213644030) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (514183/33554432:ℚ) (13300747397,13300747401) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2611335/33554432:ℚ) (174765300847,174765300855) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (30943097/33554432:ℚ) (8794908602343,8794908602353) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw102,pw3,![pw209,pw210,pw211,pw212]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw119.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011 : Fin 3 → ℚ := ![(-97141/524288:ℚ), (261923/1048576:ℚ), (-15020175/16777216:ℚ)]

private def mixed_10010101011 : ℚ := (-403219/32768:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 2 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw89,pw62] (by decide +kernel) (gx:=gap19Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw213 := cornerPower qLo qHi (16003415/16777216:ℚ) (9278906786308,9278906786316) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (274775/16777216:ℚ) (14779672720,14779672723) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2870953/16777216:ℚ) (609282994170,609282994184) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (14954839/16777216:ℚ) (8333930962468,8333930962482) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw43,pw102,![pw213,pw214,pw215,pw216]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(423857/524288:ℚ), (-925227/1048576:ℚ), (-16084073/16777216:ℚ)]

private def mixed_1001010110 : ℚ := (179405/32768:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt40 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw118,pw47,pw62] (by decide +kernel) (gx:=gap14Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw217 := cornerPower qLo qHi (32244451/33554432:ℚ) (9388327363416,9388327363423) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (261405/33554432:ℚ) (4552060259,4552060263) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (3407133/33554432:ℚ) (266416043807,266416043816) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (31195875/33554432:ℚ) (8909054702709,8909054702719) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw102,pw117,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (16357633/16777216:ℚ) (9606524765946,9606524765952) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (104705/16777216:ℚ) (3202948855,3202948858) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (2516735/16777216:ℚ) (494512506661,494512506674) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (14784769/16777216:ℚ) (8184215854862,8184215854876) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw43,pw117,![pw221,pw222,pw223,pw224]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(333309/524288:ℚ), (-180931/262144:ℚ), (-7941285/8388608:ℚ)]

private def mixed_10010101110 : ℚ := (88857/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw57,pw80] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def pw225 := cornerPower qLo qHi (16325279/16777216:ℚ) (9576426502645,9576426502651) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (189793/16777216:ℚ) (8221783889,8221783892) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1500513/16777216:ℚ) (217870437525,217870437534) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (15538847/16777216:ℚ) (8855620494486,8855620494497) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw102,pw144,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (33108487/33554432:ℚ) (9790175683098,9790175683102) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (78343/33554432:ℚ) (674179315,674179318) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (4640249/33554432:ℚ) (434696936501,434696936513) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (29438471/33554432:ℚ) (8126793480591,8126793480605) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw43,pw144,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw234 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw234.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw234 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011110 : Fin 3 → ℚ := ![(603533/1048576:ℚ), (-156849/262144:ℚ), (-7917203/8388608:ℚ)]

private def mixed_100101011110 : ℚ := (6443/8192:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 2 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw89,pw80] (by decide +kernel) (gx:=gap14Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def pw235 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (16494015/16777216:ℚ) (9733780817753,9733780817757) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (21057/16777216:ℚ) (252064223,252064226) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1856065/16777216:ℚ) (305193311346,305193311356) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (15183295/16777216:ℚ) (8536616045311,8536616045323) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw235,pw144,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (33383939/33554432:ℚ) (9919586437556,9919586437559) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (170493/33554432:ℚ) (2312210306,2312210309) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (3316221/33554432:ℚ) (255237219484,255237219493) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (30238211/33554432:ℚ) (8479485936931,8479485936943) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw235,pw3,![pw240,pw241,pw242,pw243]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw118.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw233.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw233 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111110 : Fin 3 → ℚ := ![(90299/262144:ℚ), (-115111/262144:ℚ), (-15575653/16777216:ℚ)]

private def mixed_1001010111110 : ℚ := (-3109/4096:ℚ)

private def form_1001010111110 : CornerBilinear := cornerBilinearOf 2 shift_1001010111110 mixed_1001010111110

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110) (cross:=mixed_1001010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110) (ps:=profiles) box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt46 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw103,pw80] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private def box_10010101111110 : RayRectangle := box_1001010111111.half true false

private def pw244 := cornerPower qLo qHi (4149151/4194304:ℚ) (9829911854182,9829911854186) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (12385/4194304:ℚ) (978180706,978180709) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (438369/4194304:ℚ) (278892585985,278892585995) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (3788703/4194304:ℚ) (8511248057260,8511248057272) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw235,pw233,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (33322063/33554432:ℚ) (9890461724639,9890461724642) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (29775/33554432:ℚ) (145497629,145497632) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (4426673/33554432:ℚ) (403415103649,403415103660) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (29389903/33554432:ℚ) (8105553039923,8105553039938) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw43,pw233,![pw248,pw249,pw250,pw251]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw104.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw252 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw253 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw253.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw253 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111110 : Fin 3 → ℚ := ![(387035/524288:ℚ), (-3057/8192:ℚ), (-16209411/16777216:ℚ)]

private def mixed_10010101111110 : ℚ := (-4199/2048:ℚ)

private def form_10010101111110 : CornerBilinear := cornerBilinearOf 2 shift_10010101111110 mixed_10010101111110

private theorem check_10010101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111110) (cross:=mixed_10010101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111110) (ps:=profiles) box_10010101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt51 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw89,pw77] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10010101111111 : RayRectangle := box_1001010111111.half true true

private theorem check_10010101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111111 :=
  adaptiveCornerCheck_omitted (r:=box_10010101111111) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8380708006932,8380708006945),
    (9248618931175,9248618931191),
    (9487949407744,9487949407756)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_split box_1001010111111 true check_10010101111110 check_10010101111111

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 true check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 true check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw254 := cornerPower qLo qHi (8104169/8388608:ℚ) (9467929706729,9467929706736) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (764137/8388608:ℚ) (224293622287,224293622296) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (2381591/8388608:ℚ) (1359272387138,1359272387160) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (7055593/8388608:ℚ) (7601161442018,7601161442035) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(868919/2097152:ℚ), (-841145/2097152:ℚ), (-15245699/16777216:ℚ)]

private def mixed_10010110 : ℚ := (109449/65536:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt37 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw89,pw258,pw62] (by decide +kernel) (gx:=gap15Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def pw259 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (31563531/33554432:ℚ) (9076043418278,9076043418287) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (2203403/33554432:ℚ) (133516414079,133516414086) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (8282357/33554432:ℚ) (1088887998279,1088887998298) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (29466379/33554432:ℚ) (8139007878576,8139007878590) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw259,pw43,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (32725465/33554432:ℚ) (9611271905841,9611271905846) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (1268185/33554432:ℚ) (55626816633,55626816638) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (7120423/33554432:ℚ) (856906332054,856906332071) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (28531161/33554432:ℚ) (7733398367706,7733398367722) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw259,pw102,![pw264,pw265,pw266,pw267]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw103.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(212095/524288:ℚ), (-396105/1048576:ℚ), (-15237025/16777216:ℚ)]

private def mixed_1001011100 : ℚ := (94249/65536:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 2 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt47 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw44,pw80] (by decide +kernel) (gx:=gap25Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half false true

private def box_10010111010 : RayRectangle := box_1001011101.half true false

private def pw268 := cornerPower qLo qHi (32133127/33554432:ℚ) (9337005542915,9337005542922) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1724423/33554432:ℚ) (90534726939,90534726945) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (7712761/33554432:ℚ) (972608401239,972608401257) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (28987399/33554432:ℚ) (7930315457683,7930315457698) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw259,pw235,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (32961419/33554432:ℚ) (9721338454479,9721338454484) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2552715/33554432:ℚ) (168588158799,168588158807) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (8981621/33554432:ℚ) (1238155312632,1238155312652) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (27718539/33554432:ℚ) (7387211195164,7387211195182) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw15,pw235,![pw272,pw273,pw274,pw275]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw57.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw104.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111010 : Fin 3 → ℚ := ![(294843/1048576:ℚ), (-119867/524288:ℚ), (-3700875/4194304:ℚ)]

private def mixed_10010111010 : ℚ := (24853/32768:ℚ)

private def form_10010111010 : CornerBilinear := cornerBilinearOf 2 shift_10010111010 mixed_10010111010

private theorem check_10010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111010) (cross:=mixed_10010111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111010) (ps:=profiles) box_10010111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt56 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw19,pw77] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_10010111011 : RayRectangle := box_1001011101.half true true

private theorem check_10010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111011 :=
  adaptiveCornerCheck_omitted (r:=box_10010111011) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_split box_1001011101 true check_10010111010 check_10010111011

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def box_10010111100 : RayRectangle := box_1001011110.half false false

private def pw276 := cornerPower qLo qHi (33347725/33554432:ℚ) (9902536859203,9902536859206) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (841869/33554432:ℚ) (29057550443,29057550447) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (6498163/33554432:ℚ) (741286788195,741286788211) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (28104845/33554432:ℚ) (7551052700653,7551052700670) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw259,pw117,![pw276,pw277,pw278,pw279]⟩

private def shift_10010111100 : Fin 3 → ℚ := ![(502293/1048576:ℚ), (-89125/131072:ℚ), (-121515/131072:ℚ)]

private def mixed_10010111100 : ℚ := (2693/1024:ℚ)

private def form_10010111100 : CornerBilinear := cornerBilinearOf 2 shift_10010111100 mixed_10010111100

private theorem check_10010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111100) (cross:=mixed_10010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111100) (ps:=profiles) box_10010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt58 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw47,pw77] (by decide +kernel) (gx:=gap25Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10010111101 : RayRectangle := box_1001011110.half false true

private theorem check_10010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111101 :=
  adaptiveCornerCheck_omitted (r:=box_10010111101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8655380965571,8655380965596),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_split box_1001011110 false check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half true true

private theorem check_1001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_omitted (r:=box_1001011111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8451144436577,8451144436606),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 true check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def pw280 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (3565261/4194304:ℚ) (7729500918688,7729500918704) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1468109/4194304:ℚ) (1894144269096,1894144269120) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (2201907/4194304:ℚ) (3601064635365,3601064635393) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (4089549/4194304:ℚ) (9607048821834,9607048821840) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw280,pw7,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (16107907/16777216:ℚ) (9375115413814,9375115413821) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (3524995/16777216:ℚ) (843510715335,843510715352) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (6960765/16777216:ℚ) (2479959523375,2479959523401) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (14010755/16777216:ℚ) (7515596207595,7515596207612) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw280,pw15,![pw285,pw286,pw287,pw288]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw289 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1001100 : Fin 3 → ℚ := ![(721119/2097152:ℚ), (-239213/1048576:ℚ), (-15004225/16777216:ℚ)]

private def mixed_1001100 : ℚ := (242905/262144:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw258,pw289,pw105] (by decide +kernel) (gx:=gap28Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw290 := cornerPower qLo qHi (236975/262144:ℚ) (8521565386243,8521565386255) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (73135/262144:ℚ) (1322128174220,1322128174241) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (123473/262144:ℚ) (3032271647310,3032271647337) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw280,pw280,![pw290,pw291,pw292,pw290]⟩

private def pw293 := cornerPower qLo qHi (8064681/8388608:ℚ) (9394914910232,9394914910239) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (2821801/8388608:ℚ) (1778498767160,1778498767183) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (4518231/8388608:ℚ) (3750477358917,3750477358945) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (7016105/8388608:ℚ) (7533845407929,7533845407947) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw7,pw280,![pw293,pw294,pw295,pw296]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw258.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw258.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010 : Fin 3 → ℚ := ![(241029/2097152:ℚ), (216639/2097152:ℚ), (-13419351/16777216:ℚ)]

private def mixed_10011010 : ℚ := (23267/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt36 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw46,pw17,pw120] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def pw297 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (31294217/33554432:ℚ) (8953609302911,8953609302921) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (10322697/33554432:ℚ) (1543717437060,1543717437082) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (16940279/33554432:ℚ) (3384828259995,3384828260022) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (29197065/33554432:ℚ) (8021421061039,8021421061054) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw297,pw280,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (33158217/33554432:ℚ) (9813493039578,9813493039583) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (7992393/33554432:ℚ) (1029088116968,1029088116987) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (15076279/33554432:ℚ) (2813816059831,2813816059858) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (26866761/33554432:ℚ) (7030663482561,7030663482581) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw297,pw15,![pw302,pw303,pw304,pw305]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw258.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110110 : Fin 3 → ℚ := ![(144201/1048576:ℚ), (50027/1048576:ℚ), (-1722297/2097152:ℚ)]

private def mixed_100110110 : ℚ := (9507/65536:ℚ)

private def form_100110110 : CornerBilinear := cornerBilinearOf 2 shift_100110110 mixed_100110110

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110) (cross:=mixed_100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110) (ps:=profiles) box_100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt63 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw19,pw289,pw77] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def pw306 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (16108533/16777216:ℚ) (9375692892249,9375692892256) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (4574197/16777216:ℚ) (1274791591787,1274791591807) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (8008715/16777216:ℚ) (3097263167611,3097263167639) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (14011381/16777216:ℚ) (7516128439493,7516128439511) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw297,pw306,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (8293553/8388608:ℚ) (9820997110860,9820997110864) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (2526385/8388608:ℚ) (1492563489626,1492563489648) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (4289359/8388608:ℚ) (3453857215174,3453857215202) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (6720689/8388608:ℚ) (7037298771586,7037298771606) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw7,pw306,![pw311,pw312,pw313,pw314]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw46.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw19.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw315 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_1001101110 : Fin 3 → ℚ := ![(128235/1048576:ℚ), (9275/131072:ℚ), (-3402927/4194304:ℚ)]

private def mixed_1001101110 : ℚ := (7361/65536:ℚ)

private def form_1001101110 : CornerBilinear := cornerBilinearOf 2 shift_1001101110 mixed_1001101110

private theorem check_1001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101110) (cross:=mixed_1001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101110) (ps:=profiles) box_1001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt65 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw58,pw33,pw315] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_1001101111 : RayRectangle := box_100110111.half true true

private theorem check_1001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101111 :=
  adaptiveCornerCheck_omitted (r:=box_1001101111) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_split box_100110111 true check_1001101110 check_1001101111

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def pw316 := cornerPower qLo qHi (31365175/33554432:ℚ) (8985808292225,8985808292234) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (4102199/33554432:ℚ) (357562657860,357562657871) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (10577865/33554432:ℚ) (1604634346696,1604634346718) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (29268023/33554432:ℚ) (8052341166547,8052341166562) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw259,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (16595559/16777216:ℚ) (9828930879778,9828930879782) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (2964071/16777216:ℚ) (640900529298,640900529313) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (6473113/16777216:ℚ) (2210288065179,2210288065204) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (13449831/16777216:ℚ) (7044314486344,7044314486364) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw280,pw259,![pw320,pw321,pw322,pw323]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw57.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000 : Fin 3 → ℚ := ![(378909/2097152:ℚ), (-8607/262144:ℚ), (-14185085/16777216:ℚ)]

private def mixed_100111000 : ℚ := (8975/32768:ℚ)

private def form_100111000 : CornerBilinear := cornerBilinearOf 2 shift_100111000 mixed_100111000

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000) (cross:=mixed_100111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000) (ps:=profiles) box_100111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt70 pt63 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw47,pw46,pw77] (by decide +kernel) (gx:=gap28Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_100111001 : RayRectangle := box_10011100.half true true

private def box_1001110010 : RayRectangle := box_100111001.half false false

private def pw324 := cornerPower qLo qHi (32271799/33554432:ℚ) (9400951029799,9400951029806) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (5008823/33554432:ℚ) (490680114001,490680114014) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (11768393/33554432:ℚ) (1900160074492,1900160074516) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (28077495/33554432:ℚ) (7539409323016,7539409323034) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw306,pw259,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (2081013/2097152:ℚ) (9878301274856,9878301274860) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (246005/2097152:ℚ) (334886491858,334886491868) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (671499/2097152:ℚ) (1644758171485,1644758171508) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1687797/2097152:ℚ) (7087982957953,7087982957972) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw306,pw43,![pw328,pw329,pw330,pw331]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw103.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110010 : Fin 3 → ℚ := ![(55807/262144:ℚ), (-111293/1048576:ℚ), (-7220535/8388608:ℚ)]

private def mixed_1001110010 : ℚ := (6773/16384:ℚ)

private def form_1001110010 : CornerBilinear := cornerBilinearOf 2 shift_1001110010 mixed_1001110010

private theorem check_1001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110010) (cross:=mixed_1001110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110010) (ps:=profiles) box_1001110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt56 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw89,pw258,pw315] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_1001110011 : RayRectangle := box_100111001.half false true

private theorem check_1001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110011 :=
  adaptiveCornerCheck_omitted (r:=box_1001110011) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_split box_100111001 false check_1001110010 check_1001110011

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted (r:=box_1001111) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw332 := cornerPower qLo qHi (27040407/33554432:ℚ) (7102821442616,7102821442635) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (18651799/33554432:ℚ) (3942651014252,3942651014280) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (23291241/33554432:ℚ) (5606511080482,5606511080507) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (35429015/33554432:ℚ) (10899828769454,10899828769463) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw7,pw149,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower qLo qHi (13863107/16777216:ℚ) (7390453416983,7390453417001) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (15497021/16777216:ℚ) (8817869937817,8817869937827) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (18057411/16777216:ℚ) (11236128776227,11236128776239) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw149,pw0,![pw336,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (15495529/16777216:ℚ) (8816524415045,8816524415056) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (11301225/16777216:ℚ) (5346004884568,5346004884594) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (13864599/16777216:ℚ) (7391714117682,7391714117700) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw149,pw149,![pw339,pw340,pw341,pw339]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw70.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101000 : Fin 3 → ℚ := ![(1979489/4194304:ℚ), (-100797/524288:ℚ), (-17363929/16777216:ℚ)]

private def mixed_101000 : ℚ := (144653/262144:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw88,pw80,pw63] (by decide +kernel) (gx:=gap17Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw342 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (7253829/8388608:ℚ) (7942423982939,7942423982954) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (5156677/8388608:ℚ) (4624510504547,4624510504574) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (6377659/8388608:ℚ) (6476555979796,6476555979818) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (8302405/8388608:ℚ) (9837616340569,9837616340573) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw342,pw149,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (16213043/16777216:ℚ) (9472286149659,9472286149666) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (7824435/16777216:ℚ) (2985068982267,2985068982294) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (11049933/16777216:ℚ) (5158825082386,5158825082412) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (14115891/16777216:ℚ) (7605178771094,7605178771111) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw342,pw7,![pw347,pw348,pw349,pw350]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010 : Fin 3 → ℚ := ![(182549/2097152:ℚ), (42689/262144:ℚ), (-12897395/16777216:ℚ)]

private def mixed_1010010 : ℚ := (10051/262144:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt36 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw79,pw45,pw189] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw351 := cornerPower qLo qHi (7675307/8388608:ℚ) (8686198062612,8686198062623) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (4529579/8388608:ℚ) (3765418206630,3765418206658) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (5956181/8388608:ℚ) (5811405575814,5811405575838) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw342,pw342,![pw351,pw352,pw353,pw351]⟩

private def pw354 := cornerPower qLo qHi (16335217/16777216:ℚ) (9585667911050,9585667911056) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (10043761/16777216:ℚ) (4434381632557,4434381632584) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (13024911/16777216:ℚ) (6694853675760,6694853675781) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (14238065/16777216:ℚ) (7709770082892,7709770082909) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw149,pw342,![pw354,pw355,pw356,pw357]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw79.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw79.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110 : Fin 3 → ℚ := ![(80313/1048576:ℚ), (5915/32768:ℚ), (-6335471/8388608:ℚ)]

private def mixed_10100110 : ℚ := (817/32768:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt76 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw31,pw88,pw120] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def pw358 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (31685603/33554432:ℚ) (9131741053495,9131741053504) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (19102691/33554432:ℚ) (4094778922117,4094778922145) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (24937501/33554432:ℚ) (6247455194189,6247455194212) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (29588451/33554432:ℚ) (8192514232235,8192514232249) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw358,pw342,![pw359,pw360,pw361,pw362]⟩

private def pw363 := cornerPower qLo qHi (2087821/2097152:ℚ) (9929571022532,9929571022536) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (1039245/2097152:ℚ) (3286441976895,3286441976923) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (1451123/2097152:ℚ) (5578581587326,5578581587351) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (1694605/2097152:ℚ) (7133351285849,7133351285868) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw358,pw7,![pw363,pw364,pw365,pw366]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw79.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110 : Fin 3 → ℚ := ![(45413/524288:ℚ), (79761/524288:ℚ), (-6485401/8388608:ℚ)]

private def mixed_101001110 : ℚ := (5325/131072:ℚ)

private def form_101001110 : CornerBilinear := cornerBilinearOf 2 shift_101001110 mixed_101001110

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110) (cross:=mixed_101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110) (ps:=profiles) box_101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt78 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw17,pw70,pw80] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_101001111 : RayRectangle := box_10100111.half false true

private def box_1010011110 : RayRectangle := box_101001111.half true false

private def pw367 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (32540481/33554432:ℚ) (9525305449042,9525305449048) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (17860417/33554432:ℚ) (3680822445012,3680822445039) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (24082623/33554432:ℚ) (5911426933371,5911426933395) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (28346177/33554432:ℚ) (7654079042935,7654079042951) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw358,pw367,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower qLo qHi (16761561/16777216:ℚ) (9985214581913,9985214581916) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (9421529/16777216:ℚ) (4006920853688,4006920853716) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (12598567/16777216:ℚ) (6350861656785,6350861656807) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (13615833/16777216:ℚ) (7182612677418,7182612677437) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw149,pw367,![pw372,pw373,pw374,pw375]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw31.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw33.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011110 : Fin 3 → ℚ := ![(85645/1048576:ℚ), (21201/131072:ℚ), (-6432463/8388608:ℚ)]

private def mixed_1010011110 : ℚ := (1095/32768:ℚ)

private def form_1010011110 : CornerBilinear := cornerBilinearOf 2 shift_1010011110 mixed_1010011110

private theorem check_1010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011110) (cross:=mixed_1010011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011110) (ps:=profiles) box_1010011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt83 pt80 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw79,pw45,pw77] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1010011111 : RayRectangle := box_101001111.half true true

private theorem check_1010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011111 :=
  adaptiveCornerCheck_omitted (r:=box_1010011111) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_split box_101001111 true check_1010011110 check_1010011111

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def pw376 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (14853329/16777216:ℚ) (8244449699989,8244449700003) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (16603951/16777216:ℚ) (9836809734371,9836809734375) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (16950481/16777216:ℚ) (10164179117358,10164179117362) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw376,pw0,![pw377,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (16483729/16777216:ℚ) (9724161562240,9724161562245) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (12289425/16777216:ℚ) (6105645182999,6105645183022) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (14973551/16777216:ℚ) (8350464517140,8350464517153) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (14386577/16777216:ℚ) (7837617514545,7837617514561) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw376,pw149,![pw380,pw381,pw382,pw383]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw70.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100 : Fin 3 → ℚ := ![(33221/524288:ℚ), (226299/1048576:ℚ), (-6111383/8388608:ℚ)]

private def mixed_1010100 : ℚ := (1011/131072:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw77,pw120,pw71] (by decide +kernel) (gx:=gap47Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def pw384 := cornerPower qLo qHi (7830819/8388608:ℚ) (8966790402022,8966790402032) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (6782243/8388608:ℚ) (7139728926648,7139728926667) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (7897821/8388608:ℚ) (9088695196503,9088695196512) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw376,pw376,![pw384,pw385,pw386,pw384]⟩

private def pw387 := cornerPower qLo qHi (15843551/16777216:ℚ) (9132425781743,9132425781752) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (17710881/16777216:ℚ) (10896292289012,10896292289021) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw387,pw387,pw388,pw387]⟩

private def pw389 := cornerPower qLo qHi (33302879/33554432:ℚ) (9881438335193,9881438335196) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (29108575/33554432:ℚ) (7982922899353,7982922899368) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (33805985/33554432:ℚ) (10119082748435,10119082748439) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw376,![pw389,pw390,pw391,pw390]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw315.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw315 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw315.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw315 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(30859/524288:ℚ), (474647/2097152:ℚ), (-6023187/8388608:ℚ)]

private def mixed_10101010 : ℚ := (841/262144:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw62,pw189,pw105] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw392 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (8035451/8388608:ℚ) (9341002021709,9341002021716) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (6462587/8388608:ℚ) (6613782434076,6613782434097) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (7693189/8388608:ℚ) (8718295088883,8718295088894) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (7511163/8388608:ℚ) (8393617963094,8393617963107) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw376,pw392,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (4039133/4194304:ℚ) (9420010543562,9420010543569) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (3514845/4194304:ℚ) (7556979106519,7556979106537) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (4087331/4194304:ℚ) (9598791747158,9598791747164) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (3776989/4194304:ℚ) (8469577067220,8469577067232) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw397,pw376,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower qLo qHi (33131027/33554432:ℚ) (9800741680833,9800741680838) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (26839571/33554432:ℚ) (7019389415595,7019389415615) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (31880685/33554432:ℚ) (9221011661139,9221011661147) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (28936723/33554432:ℚ) (7908353029179,7908353029194) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw397,pw392,![pw402,pw403,pw404,pw405]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw315.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw315 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap51Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw56.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100 : Fin 3 → ℚ := ![(33349/524288:ℚ), (111069/524288:ℚ), (-1532395/2097152:ℚ)]

private def mixed_1010101100 : ℚ := (565/65536:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw88,pw120,pw80] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted (r:=box_1010101101) (main:=2) ![⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted (r:=box_101010111) (main:=2) ![⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def pw406 := cornerPower qLo qHi (31826553/33554432:ℚ) (9196208432999,9196208433007) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (21340793/33554432:ℚ) (4880816934937,4880816934963) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (26893703/33554432:ℚ) (7041841303931,7041841303951) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (29729401/33554432:ℚ) (8254455961411,8254455961425) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw149,pw358,![pw406,pw407,pw408,pw409]⟩

private def pw410 := cornerPower qLo qHi (1998699/2097152:ℚ) (9266207020847,9266207020855) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (1474411/2097152:ℚ) (5721142345643,5721142345667) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (1802389/2097152:ℚ) (7865728978917,7865728978932) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (1867627/2097152:ℚ) (8321725000405,8321725000418) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw392,pw149,![pw410,pw411,pw412,pw413]⟩

private def pw414 := cornerPower qLo qHi (8203353/8388608:ℚ) (9652242867883,9652242867888) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (5581913/8388608:ℚ) (5243355419215,5243355419241) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (7000999/8388608:ℚ) (7508152370932,7508152370950) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (7154777/8388608:ℚ) (7771214940118,7771214940135) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw392,pw358,![pw414,pw415,pw416,pw417]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw70.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap53Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw31.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(37827/524288:ℚ), (197877/1048576:ℚ), (-6282359/8388608:ℚ)]

private def mixed_1010110000 : ℚ := (1267/65536:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt93 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw18,pw315,pw80] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted (r:=box_1010110001) (main:=2) ![⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted (r:=box_101011001) (main:=2) ![⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def pw418 := cornerPower qLo qHi (15724041/16777216:ℚ) (9023483454460,9023483454470) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (7335433/16777216:ℚ) (2694835497519,2694835497546) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (10490359/16777216:ℚ) (4750937511314,4750937511341) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (14675465/16777216:ℚ) (8088523660432,8088523660447) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw367,pw7,![pw418,pw419,pw420,pw421]⟩

private def pw422 := cornerPower qLo qHi (16612915/16777216:ℚ) (9845228186238,9845228186242) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (6127155/16777216:ℚ) (2026005749436,2026005749460) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (9601485/16777216:ℚ) (4128900625528,4128900625555) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (13467187/16777216:ℚ) (7058727486638,7058727486657) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw367,pw280,![pw422,pw423,pw424,pw425]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw426 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_101100000 : Fin 3 → ℚ := ![(110561/1048576:ℚ), (232131/2097152:ℚ), (-13339723/16777216:ℚ)]

private def mixed_101100000 : ℚ := (9697/131072:ℚ)

private def form_101100000 : CornerBilinear := cornerBilinearOf 2 shift_101100000 mixed_101100000

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000) (cross:=mixed_101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000) (ps:=profiles) box_101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt65 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw46,pw426,pw80] (by decide +kernel) (gx:=gap54Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_101100001 : RayRectangle := box_10110000.half false true

private def box_1011000010 : RayRectangle := box_101100001.half true false

private def pw427 := cornerPower qLo qHi (32330621/33554432:ℚ) (9428124105481,9428124105488) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (13456253/33554432:ℚ) (2349882087237,2349882087262) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (20098179/33554432:ℚ) (4438110938710,4438110938737) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (28136317/33554432:ℚ) (7564459090274,7564459090291) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw367,pw297,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (16652347/16777216:ℚ) (9882291908703,9882291908707) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (7215163/16777216:ℚ) (2625142300942,2625142300969) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (10610629/16777216:ℚ) (4837557243303,4837557243329) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (13506619/16777216:ℚ) (7091513524506,7091513524526) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw342,pw297,![pw431,pw432,pw433,pw434]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw33.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw46.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000010 : Fin 3 → ℚ := ![(25505/262144:ℚ), (65329/524288:ℚ), (-6606087/8388608:ℚ)]

private def mixed_1011000010 : ℚ := (3931/65536:ℚ)

private def form_1011000010 : CornerBilinear := cornerBilinearOf 2 shift_1011000010 mixed_1011000010

private theorem check_1011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000010) (cross:=mixed_1011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000010) (ps:=profiles) box_1011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt78 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw32,pw31,pw315] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_1011000011 : RayRectangle := box_101100001.half true true

private theorem check_1011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000011 :=
  adaptiveCornerCheck_omitted (r:=box_1011000011) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_split box_101100001 true check_1011000010 check_1011000011

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted (r:=box_10110001) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted (r:=box_1011001) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private def box_101110 : RayRectangle := box_10111.half true false

private theorem check_101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_omitted (r:=box_101110) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (2962962962958,2962962963027),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private theorem check_101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_omitted (r:=box_101111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def pw435 := cornerPower qLo qHi (32300889/33554432:ℚ) (9414385662492,9414385662499) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (2302119/33554432:ℚ) (143120739318,143120739325) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (1253543/33554432:ℚ) (54612322391,54612322396) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (31252313/33554432:ℚ) (8934614343507,8934614343517) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw3,pw117,![pw435,pw436,pw437,pw438]⟩

private def pw439 := cornerPower qLo qHi (33067909/33554432:ℚ) (9771164679448,9771164679453) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (1535099/33554432:ℚ) (75294426993,75294426999) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (30970757/33554432:ℚ) (8807372452982,8807372452992) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw117,pw117,![pw439,pw440,pw440,pw441]⟩

private def shift_110000000000 : Fin 3 → ℚ := ![(-4573/524288:ℚ), (56679/262144:ℚ), (-15112743/16777216:ℚ)]

private def mixed_110000000000 : ℚ := (-238159/16384:ℚ)

private def form_110000000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000 mixed_110000000000

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000) (cross:=mixed_110000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000) (ps:=profiles) box_110000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt100 pt45 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw104,pw62] (by decide +kernel) (gx:=gap18Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def pw442 := cornerPower qLo qHi (16389271/16777216:ℚ) (9635990645232,9635990645238) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (912233/16777216:ℚ) (98999738266,98999738272) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (650089/16777216:ℚ) (57867380061,57867380066) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (15602839/16777216:ℚ) (8913492345702,8913492345712) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw144,pw117,![pw442,pw443,pw444,pw445]⟩

private def pw446 := cornerPower qLo qHi (8288247/8388608:ℚ) (9811040307842,9811040307846) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (624649/8388608:ℚ) (162958473208,162958473216) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (231433/8388608:ℚ) (33777231944,33777231948) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (7632887/8388608:ℚ) (8610231847535,8610231847546) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw144,pw102,![pw446,pw447,pw448,pw449]⟩

private def gap57Cap : ℚ := 4*(pw233.cert.values.hi)

private theorem gap57 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_uniform pw233 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000010 : Fin 3 → ℚ := ![(-354485/262144:ℚ), (5433/262144:ℚ), (-15010251/16777216:ℚ)]

private def mixed_1100000000010 : ℚ := (4343/256:ℚ)

private def form_1100000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010 mixed_1100000000010

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010) (cross:=mixed_1100000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010) (ps:=profiles) box_1100000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt25 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw118,pw80] (by decide +kernel) (gx:=gap57Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def box_11000000000110 : RayRectangle := box_1100000000011.half true false

private def pw450 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (16486809/16777216:ℚ) (9727041546678,9727041546683) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (1076839/16777216:ℚ) (128772363091,128772363098) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (552551/16777216:ℚ) (44723394303,44723394308) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (15438233/16777216:ℚ) (8764910817686,8764910817697) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw144,pw450,![pw451,pw452,pw453,pw454]⟩

private def pw455 := cornerPower qLo qHi (33279699/33554432:ℚ) (9870539442456,9870539442460) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (1847597/33554432:ℚ) (100996454361,100996454367) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (1323309/33554432:ℚ) (59507565190,59507565195) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (30658259/33554432:ℚ) (8666937437920,8666937437931) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw117,pw450,![pw455,pw456,pw457,pw458]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw234.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw234 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw119.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000110 : Fin 3 → ℚ := ![(6205/262144:ℚ), (41891/131072:ℚ), (-15355235/16777216:ℚ)]

private def mixed_11000000000110 : ℚ := (-8357/2048:ℚ)

private def form_11000000000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000110 mixed_11000000000110

private theorem check_11000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000110) (cross:=mixed_11000000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000110) (ps:=profiles) box_11000000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt101 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw118,pw80] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_11000000000111 : RayRectangle := box_1100000000011.half true true

private def pw459 := cornerPower qLo qHi (8368785/8388608:ℚ) (9962571872180,9962571872184) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (544111/8388608:ℚ) (130936507933,130936507939) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (281967/8388608:ℚ) (46192454800,46192454804) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (7582353/8388608:ℚ) (8520056852308,8520056852321) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw117,pw102,![pw459,pw460,pw461,pw462]⟩

private def pw463 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap60Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw463.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw463 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000111 : Fin 3 → ℚ := ![(1069/65536:ℚ), (98845/262144:ℚ), (-1925053/2097152:ℚ)]

private def mixed_11000000000111 : ℚ := (-16071/4096:ℚ)

private def form_11000000000111 : CornerBilinear := cornerBilinearOf 2 shift_11000000000111 mixed_11000000000111

private theorem check_11000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000111) (cross:=mixed_11000000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000111) (ps:=profiles) box_11000000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt103 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw118,pw80] (by decide +kernel) (gx:=gap58Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_split box_1100000000011 true check_11000000000110 check_11000000000111

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def pw464 := cornerPower qLo qHi (16372529/16777216:ℚ) (9620393925508,9620393925514) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (666831/16777216:ℚ) (60247149498,60247149503) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (928975/16777216:ℚ) (101894906040,101894906046) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (15586097/16777216:ℚ) (8898338102273,8898338102283) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw117,pw144,![pw464,pw465,pw466,pw467]⟩

private def pw468 := cornerPower qLo qHi (33330587/33554432:ℚ) (9894472050002,9894472050006) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (748133/33554432:ℚ) (24099319461,24099319465) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (2320997/33554432:ℚ) (144985353467,144985353475) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (30709147/33554432:ℚ) (8689749433883,8689749433894) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw102,pw144,![pw468,pw469,pw470,pw471]⟩

private def shift_1100000000100 : Fin 3 → ℚ := ![(-97141/524288:ℚ), (-49997/131072:ℚ), (-15020175/16777216:ℚ)]

private def mixed_1100000000100 : ℚ := (8975/2048:ℚ)

private def form_1100000000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100 mixed_1100000000100

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100) (cross:=mixed_1100000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100) (ps:=profiles) box_1100000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt107 pt46 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw104,pw80] (by decide +kernel) (gx:=gap19Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def pw472 := cornerPower qLo qHi (16547733/16777216:ℚ) (9784073791059,9784073791064) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (491627/16777216:ℚ) (37163711540,37163711544) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (1015915/16777216:ℚ) (117417700164,117417700170) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (15499157/16777216:ℚ) (8819796367735,8819796367746) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw450,pw144,![pw472,pw473,pw474,pw475]⟩

private def pw476 := cornerPower qLo qHi (4167705/4194304:ℚ) (9899673098990,9899673098993) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (157671/4194304:ℚ) (55153632651,55153632656) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (223207/4194304:ℚ) (95682761932,95682761938) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (3840025/4194304:ℚ) (8694707181063,8694707181074) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw450,pw117,![pw476,pw477,pw478,pw479]⟩

private def shift_11000000001010 : Fin 3 → ℚ := ![(-164941/262144:ℚ), (-214061/262144:ℚ), (-14790821/16777216:ℚ)]

private def mixed_11000000001010 : ℚ := (76677/4096:ℚ)

private def form_11000000001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010 mixed_11000000001010

private theorem check_11000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010) (cross:=mixed_11000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010) (ps:=profiles) box_11000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt101 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw118,pw80] (by decide +kernel) (gx:=gap59Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_11000000001011 : RayRectangle := box_1100000000101.half false true

private def box_110000000010110 : RayRectangle := box_11000000001011.half true false

private def pw480 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (8305259/8388608:ℚ) (9842976807083,9842976807087) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (279957/8388608:ℚ) (45671643398,45671643403) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (476565/8388608:ℚ) (106126004416,106126004423) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (7715435/8388608:ℚ) (8758286165024,8758286165034) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw450,pw480,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (16733295/16777216:ℚ) (9958539118223,9958539118226) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (437137/16777216:ℚ) (30850145171,30850145175) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (1092497/16777216:ℚ) (131752708339,131752708346) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (15291503/16777216:ℚ) (8633243716807,8633243716818) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw102,pw480,![pw485,pw486,pw487,pw488]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw234.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw234 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010110 : Fin 3 → ℚ := ![(47889/262144:ℚ), (36801/131072:ℚ), (-15424345/16777216:ℚ)]

private def mixed_110000000010110 : ℚ := (-10433/2048:ℚ)

private def form_110000000010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010110 mixed_110000000010110

private theorem check_110000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010110) (cross:=mixed_110000000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010110) (ps:=profiles) box_110000000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt111 pt108 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw104,pw80] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_110000000010111 : RayRectangle := box_11000000001011.half true true

private def box_1100000000101110 : RayRectangle := box_110000000010111.half false false

private def pw489 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (33346271/33554432:ℚ) (9901852540963,9901852540967) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (994593/33554432:ℚ) (37845276359,37845276363) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (2043169/33554432:ℚ) (118457974058,118457974065) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (30724831/33554432:ℚ) (8696784694502,8696784694513) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw489,pw480,![pw490,pw491,pw492,pw493]⟩

private def pw494 := cornerPower qLo qHi (8367927/8388608:ℚ) (9960953038196,9960953038199) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (282825/8388608:ℚ) (46415434446,46415434451) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (479433/8388608:ℚ) (107140058073,107140058079) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (7647031/8388608:ℚ) (8635533710891,8635533710902) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw489,pw117,![pw494,pw495,pw496,pw497]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw463.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw463 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw498 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap63Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw498.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw498 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101110 : Fin 3 → ℚ := ![(1271/8192:ℚ), (19733/65536:ℚ), (-1927199/2097152:ℚ)]

private def mixed_1100000000101110 : ℚ := (-4833/1024:ℚ)

private def form_1100000000101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101110 mixed_1100000000101110

private theorem check_1100000000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101110) (cross:=mixed_1100000000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101110) (ps:=profiles) box_1100000000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt110 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw118,pw80] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_1100000000101111 : RayRectangle := box_110000000010111.half false true

private theorem check_1100000000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101111) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9440428223900,9440428223913),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010111 :=
  adaptiveCornerCheck_split box_110000000010111 false check_1100000000101110 check_1100000000101111

private theorem check_11000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011 :=
  adaptiveCornerCheck_split box_11000000001011 true check_110000000010110 check_110000000010111

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_split box_1100000000101 false check_11000000001010 check_11000000001011

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def box_1100000000110 : RayRectangle := box_110000000011.half false false

private def box_11000000001100 : RayRectangle := box_1100000000110.half true false

private def box_110000000011000 : RayRectangle := box_11000000001100.half false false

private def pw499 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (33207003/33554432:ℚ) (9836387660879,9836387660883) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (1396005/33554432:ℚ) (64771515198,64771515203) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (1658149/33554432:ℚ) (85082204224,85082204230) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (30847707/33554432:ℚ) (8751974986370,8751974986381) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw499,pw117,![pw500,pw501,pw502,pw503]⟩

private def pw504 := cornerPower qLo qHi (33426443/33554432:ℚ) (9939611157358,9939611157361) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (1700853/33554432:ℚ) (88581255896,88581255902) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (1438709/33554432:ℚ) (67939892392,67939892398) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (30542859/33554432:ℚ) (8615288150271,8615288150283) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw499,pw450,![pw504,pw505,pw506,pw507]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw119.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000011000 : Fin 3 → ℚ := ![(3639/65536:ℚ), (40477/131072:ℚ), (-15371937/16777216:ℚ)]

private def mixed_110000000011000 : ℚ := (-3825/1024:ℚ)

private def form_110000000011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000011000 mixed_110000000011000

private theorem check_110000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011000) (cross:=mixed_110000000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011000) (ps:=profiles) box_110000000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt105 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw118,pw80] (by decide +kernel) (gx:=gap64Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_110000000011001 : RayRectangle := box_11000000001100.half false true

private def box_1100000000110010 : RayRectangle := box_110000000011001.half true false

private def pw508 := cornerPower qLo qHi (33318423/33554432:ℚ) (9888749379975,9888749379979) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (1546729/33554432:ℚ) (76200546365,76200546371) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (30696983/33554432:ℚ) (8684294561639,8684294561650) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw499,pw499,![pw508,pw509,pw509,pw510]⟩

private def pw511 := cornerPower qLo qHi (16728767/16777216:ℚ) (9954268357883,9954268357887) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (703809/16777216:ℚ) (65627595843,65627595849) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (834881/16777216:ℚ) (86028586169,86028586175) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (15286975/16777216:ℚ) (8629192256200,8629192256212) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw450,pw499,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw515.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw515 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000110010 : Fin 3 → ℚ := ![(14331/131072:ℚ), (21011/65536:ℚ), (-7700201/8388608:ℚ)]

private def mixed_1100000000110010 : ℚ := (-2237/512:ℚ)

private def form_1100000000110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000110010 mixed_1100000000110010

private theorem check_1100000000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000110010) (cross:=mixed_1100000000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000110010) (ps:=profiles) box_1100000000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt117 pt110 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw118,pw80] (by decide +kernel) (gx:=gap65Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_1100000000110011 : RayRectangle := box_110000000011001.half true true

private theorem check_1100000000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000110011) (main:=2) ![⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9440428223900,9440428223913),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011001 :=
  adaptiveCornerCheck_split box_110000000011001 true check_1100000000110010 check_1100000000110011

private theorem check_11000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001100 :=
  adaptiveCornerCheck_split box_11000000001100 false check_110000000011000 check_110000000011001

private def box_11000000001101 : RayRectangle := box_1100000000110.half true true

private theorem check_11000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001101) (main:=2) ![⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9344872755736,9344872755750),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110 :=
  adaptiveCornerCheck_split box_1100000000110 true check_11000000001100 check_11000000001101

private def box_1100000000111 : RayRectangle := box_110000000011.half false true

private theorem check_1100000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000111) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9248618931175,9248618931191),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_split box_110000000011 false check_1100000000110 check_1100000000111

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def box_110000000100 : RayRectangle := box_11000000010.half false false

private def box_1100000001000 : RayRectangle := box_110000000100.half true false

private def box_11000000010000 : RayRectangle := box_1100000001000.half false false

private def pw516 := cornerPower qLo qHi (16548285/16777216:ℚ) (9784591092301,9784591092306) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (1801795/16777216:ℚ) (291171139102,291171139112) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (228931/16777216:ℚ) (11066765335,11066765339) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (14975421/16777216:ℚ) (8352117476933,8352117476946) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw3,pw235,![pw516,pw517,pw518,pw519]⟩

private def pw520 := cornerPower qLo qHi (16492865/16777216:ℚ) (9732705187142,9732705187147) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (1332927/16777216:ℚ) (180583597148,180583597156) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (415423/16777216:ℚ) (28456841806,28456841810) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (15313217/16777216:ℚ) (8652682225911,8652682225923) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw233,pw102,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower qLo qHi (4160481/4194304:ℚ) (9872489914637,9872489914641) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (427039/4194304:ℚ) (267554529544,267554529553) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (66591/4194304:ℚ) (14069062122,14069062126) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (3734497/4194304:ℚ) (8319052102644,8319052102657) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw233,pw235,![pw524,pw525,pw526,pw527]⟩

private def gap66Cap : ℚ := 4*(pw252.cert.values.hi)

private theorem gap66 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_uniform pw252 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000010000 : Fin 3 → ℚ := ![(-8629/131072:ℚ), (242029/524288:ℚ), (-15472577/16777216:ℚ)]

private def mixed_11000000010000 : ℚ := (-15859/4096:ℚ)

private def form_11000000010000 : CornerBilinear := cornerBilinearOf 2 shift_11000000010000 mixed_11000000010000

private theorem check_11000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000010000) (cross:=mixed_11000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000010000) (ps:=profiles) box_11000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt119 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw103,pw119,pw80] (by decide +kernel) (gx:=gap66Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11000000010001 : RayRectangle := box_1100000001000.half false true

private def pw528 := cornerPower qLo qHi (33466807/33554432:ℚ) (9958641462537,9958641462540) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (3233353/33554432:ℚ) (245202402834,245202402843) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (611913/33554432:ℚ) (17524868900,17524868904) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (29796791/33554432:ℚ) (8284131901891,8284131901905) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw144,pw235,![pw528,pw529,pw530,pw531]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw253.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw253 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000010001 : Fin 3 → ℚ := ![(-299/8192:ℚ), (241871/524288:ℚ), (-7738211/8388608:ℚ)]

private def mixed_11000000010001 : ℚ := (-15701/4096:ℚ)

private def form_11000000010001 : CornerBilinear := cornerBilinearOf 2 shift_11000000010001 mixed_11000000010001

private theorem check_11000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000010001) (cross:=mixed_11000000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000010001) (ps:=profiles) box_11000000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt121 pt103 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw103,pw119,pw80] (by decide +kernel) (gx:=gap67Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1100000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001000 :=
  adaptiveCornerCheck_split box_1100000001000 false check_11000000010000 check_11000000010001

private def box_1100000001001 : RayRectangle := box_110000000100.half true true

private theorem check_1100000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000001001) (main:=2) ![⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8207361466354,8207361466368),
    (9151649036351,9151649036368),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000100 :=
  adaptiveCornerCheck_split box_110000000100 true check_1100000001000 check_1100000001001

private def box_110000000101 : RayRectangle := box_11000000010.half false true

private theorem check_110000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000101) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8207361466354,8207361466368),
    (9053944576526,9053944576545),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010 :=
  adaptiveCornerCheck_split box_11000000010 false check_110000000100 check_110000000101

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private theorem check_11000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000011) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def box_1100000010000 : RayRectangle := box_110000001000.half false false

private def box_11000000100000 : RayRectangle := box_1100000010000.half true false

private def box_110000001000000 : RayRectangle := box_11000000100000.half false false

private def pw532 := cornerPower qLo qHi (8297161/8388608:ℚ) (9827769715630,9827769715634) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (156983/8388608:ℚ) (18257558896,18257558899) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (615735/8388608:ℚ) (159288081263,159288081271) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (7707337/8388608:ℚ) (8743720775047,8743720775058) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw102,pw233,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (33227129/33554432:ℚ) (9845838260996,9845838261000) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (327303/33554432:ℚ) (6500661513,6500661516) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (2948743/33554432:ℚ) (211885163629,211885163638) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (30605689/33554432:ℚ) (8643394685934,8643394685946) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw536,pw3,![pw537,pw538,pw539,pw540]⟩

private def pw541 := cornerPower qLo qHi (521709/524288:ℚ) (9922147115725,9922147115728) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (6675/524288:ℚ) (9915349092,9915349095) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (43539/524288:ℚ) (193706658264,193706658272) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (476653/524288:ℚ) (8598722353057,8598722353069) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw536,pw233,![pw541,pw542,pw543,pw544]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw118.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001000000 : Fin 3 → ℚ := ![(147/512:ℚ), (38085/131072:ℚ), (-15515513/16777216:ℚ)]

private def mixed_110000001000000 : ℚ := (-3463/512:ℚ)

private def form_110000001000000 : CornerBilinear := cornerBilinearOf 2 shift_110000001000000 mixed_110000001000000

private theorem check_110000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000000) (cross:=mixed_110000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000000) (ps:=profiles) box_110000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt123 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw104,pw80] (by decide +kernel) (gx:=gap68Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_110000001000001 : RayRectangle := box_11000000100000.half false true

private def box_1100000010000010 : RayRectangle := box_110000001000001.half true false

private def pw545 := cornerPower qLo qHi (8327317/8388608:ℚ) (9884443128702,9884443128705) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (94059/8388608:ℚ) (8107075332,8107075336) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (716651/8388608:ℚ) (202606929040,202606929049) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (7639189/8388608:ℚ) (8621501960095,8621501960107) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw536,pw252,![pw545,pw546,pw547,pw548]⟩

private def pw549 := cornerPower qLo qHi (4184357/4194304:ℚ) (9962437909040,9962437909043) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (26331/4194304:ℚ) (3233012519,3233012522) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (403163/4194304:ℚ) (244235648587,244235648597) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (3774757/4194304:ℚ) (8461645589484,8461645589496) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw235,pw252,![pw549,pw550,pw551,pw552]⟩

private def pw553 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap69Cap : ℚ := cornerBlendUpper qHi (5/64:ℚ) (3/32:ℚ) pw553.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((5/64:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw553 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw554 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap70Cap : ℚ := 4*(pw554.cert.values.hi)

private theorem gap70 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_uniform pw554 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000010000010 : Fin 3 → ℚ := ![(52667/131072:ℚ), (27287/65536:ℚ), (-15665863/16777216:ℚ)]

private def mixed_1100000010000010 : ℚ := (-4389/512:ℚ)

private def form_1100000010000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000010000010 mixed_1100000010000010

private theorem check_1100000010000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000010) (cross:=mixed_1100000010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000010) (ps:=profiles) box_1100000010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt126 pt53 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw103,pw80] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_1100000010000011 : RayRectangle := box_110000001000001.half true true

private theorem check_1100000010000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010000011) (main:=2) ![⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8584630565472,8584630565484),
    (9392736706477,9392736706490),
    (9511646768878,9511646768889)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000001 :=
  adaptiveCornerCheck_split box_110000001000001 true check_1100000010000010 check_1100000010000011

private theorem check_11000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000 :=
  adaptiveCornerCheck_split box_11000000100000 false check_110000001000000 check_110000001000001

private def box_11000000100001 : RayRectangle := box_1100000010000.half true true

private def box_110000001000010 : RayRectangle := box_11000000100001.half false false

private def box_1100000010000100 : RayRectangle := box_110000001000010.half false false

private def pw555 := cornerPower qLo qHi (9/128:ℚ) (148795504765,148795504772) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (16646055/16777216:ℚ) (9876374358767,9876374358771) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (262233/16777216:ℚ) (13724803304,13724803308) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (1310809/16777216:ℚ) (175857322078,175857322086) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (15335335/16777216:ℚ) (8672498981634,8672498981646) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw555,pw233,![pw556,pw557,pw558,pw559]⟩

private def pw560 := cornerPower qLo qHi (33440137/33554432:ℚ) (9946065924470,9946065924473) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (638583/33554432:ℚ) (18750827768,18750827772) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (2473591/33554432:ℚ) (160381250652,160381250660) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (30556553/33554432:ℚ) (8621411180159,8621411180171) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw555,pw144,![pw560,pw561,pw562,pw563]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (9/128:ℚ) pw118.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((9/128:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000010000100 : Fin 3 → ℚ := ![(16845/65536:ℚ), (37801/131072:ℚ), (-15490429/16777216:ℚ)]

private def mixed_1100000010000100 : ℚ := (-1521/256:ℚ)

private def form_1100000010000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000010000100 mixed_1100000010000100

private theorem check_1100000010000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000100) (cross:=mixed_1100000010000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000100) (ps:=profiles) box_1100000010000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt108 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw104,pw80] (by decide +kernel) (gx:=gap71Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_1100000010000101 : RayRectangle := box_110000001000010.half false true

private def box_11000000100001010 : RayRectangle := box_1100000010000101.half true false

private def pw564 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (8341739/8388608:ℚ) (9911589480554,9911589480557) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (145173/8388608:ℚ) (16128970561,16128970564) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (636693/8388608:ℚ) (167966497918,167966497926) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (7653611/8388608:ℚ) (8647313851935,8647313851946) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw555,pw564,![pw565,pw566,pw567,pw568]⟩

private def pw569 := cornerPower qLo qHi (33467569/33554432:ℚ) (9959000849793,9959000849796) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (480079/33554432:ℚ) (11929884273,11929884277) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (2708303/33554432:ℚ) (185162294148,185162294156) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (30452913/33554432:ℚ) (8575110310625,8575110310636) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw536,pw564,![pw569,pw570,pw571,pw572]⟩

private def pw573 := cornerPower (2-qHi) (2-qLo) (128/9:ℚ) (30097105556683,30097105557538) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (9/128:ℚ) (5/64:ℚ) pw573.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((9/128:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw573 (B:=(9/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap73Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw253.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw253 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100001010 : Fin 3 → ℚ := ![(10125/32768:ℚ), (20813/65536:ℚ), (-7775027/8388608:ℚ)]

private def mixed_11000000100001010 : ℚ := (-3347/512:ℚ)

private def form_11000000100001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000100001010 mixed_11000000100001010

private theorem check_11000000100001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100001010) (cross:=mixed_11000000100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100001010) (ps:=profiles) box_11000000100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt130 pt125 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw104,pw80] (by decide +kernel) (gx:=gap72Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private def box_11000000100001011 : RayRectangle := box_1100000010000101.half true true

private theorem check_11000000100001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000100001011) (main:=2) ![⟨(162108753883,162108753890),
    (2116202734453,2116202734516),
    (2250731490695,2250731490759)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8643225937030,8643225937042),
    (9440428223900,9440428223913),
    (9511646768878,9511646768889)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000101 :=
  adaptiveCornerCheck_split box_1100000010000101 true check_11000000100001010 check_11000000100001011

private theorem check_110000001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000010 :=
  adaptiveCornerCheck_split box_110000001000010 false check_1100000010000100 check_1100000010000101

private def box_110000001000011 : RayRectangle := box_11000000100001.half false true

private theorem check_110000001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000011 :=
  adaptiveCornerCheck_omitted (r:=box_110000001000011) (main:=2) ![⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8497013663742,8497013663754),
    (9344872755736,9344872755750),
    (9487949407744,9487949407756)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001 :=
  adaptiveCornerCheck_split box_11000000100001 false check_110000001000010 check_110000001000011

private theorem check_1100000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000 :=
  adaptiveCornerCheck_split box_1100000010000 true check_11000000100000 check_11000000100001

private def box_1100000010001 : RayRectangle := box_110000001000.half false true

private theorem check_1100000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010001) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8207361466354,8207361466368),
    (9151649036351,9151649036368),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_split box_110000001000 false check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def box_1100000010010 : RayRectangle := box_110000001001.half false false

private def box_11000000100100 : RayRectangle := box_1100000010010.half false false

private def box_110000001001000 : RayRectangle := box_11000000100100.half true false

private def box_1100000010010000 : RayRectangle := box_110000001001000.half false false

private def box_11000000100100000 : RayRectangle := box_1100000010010000.half true false

private def pw574 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (33399303/33554432:ℚ) (9926823090231,9926823090234) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (810489/33554432:ℚ) (27359694977,27359694981) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (2252281/33554432:ℚ) (138241103456,138241103463) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (30646791/33554432:ℚ) (8661799636322,8661799636334) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw102,pw574,![pw575,pw576,pw577,pw578]⟩

private def pw579 := cornerPower qLo qHi (16755863/16777216:ℚ) (9979835090831,9979835090834) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (349033/16777216:ℚ) (21593618287,21593618291) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (1201001/16777216:ℚ) (153086942092,153086942100) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (15248535/16777216:ℚ) (8594826071123,8594826071135) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw555,pw574,![pw579,pw580,pw581,pw582]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw234.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw234 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100100000 : Fin 3 → ℚ := ![(16507/65536:ℚ), (4951/16384:ℚ), (-15494043/16777216:ℚ)]

private def mixed_11000000100100000 : ℚ := (-2873/512:ℚ)

private def form_11000000100100000 : CornerBilinear := cornerBilinearOf 2 shift_11000000100100000 mixed_11000000100100000

private theorem check_11000000100100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100100000) (cross:=mixed_11000000100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100100000) (ps:=profiles) box_11000000100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt132 pt129 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw104,pw80] (by decide +kernel) (gx:=gap71Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_11000000100100001 : RayRectangle := box_1100000010010000.half true true

private theorem check_11000000100100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000100100001) (main:=2) ![⟨(135908106450,135908106457),
    (1975308641971,1975308642033),
    (2116202734453,2116202734516)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8643225937030,8643225937042),
    (9440428223900,9440428223913),
    (9511646768878,9511646768889)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010000 :=
  adaptiveCornerCheck_split box_1100000010010000 true check_11000000100100000 check_11000000100100001

private def box_1100000010010001 : RayRectangle := box_110000001001000.half false true

private theorem check_1100000010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010010001) (main:=2) ![⟨(162108753883,162108753890),
    (2116202734453,2116202734516),
    (2250731490695,2250731490759)⟩,⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9392736706477,9392736706490),
    (9487949407744,9487949407756)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001000 :=
  adaptiveCornerCheck_split box_110000001001000 false check_1100000010010000 check_1100000010010001

private def box_110000001001001 : RayRectangle := box_11000000100100.half true true

private theorem check_110000001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001001 :=
  adaptiveCornerCheck_omitted (r:=box_110000001001001) (main:=2) ![⟨(148795504765,148795504772),
    (1975308641971,1975308642033),
    (2250731490695,2250731490759)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8497013663742,8497013663754),
    (9344872755736,9344872755750),
    (9487949407744,9487949407756)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100 :=
  adaptiveCornerCheck_split box_11000000100100 true check_110000001001000 check_110000001001001

private def box_11000000100101 : RayRectangle := box_1100000010010.half false true

private theorem check_11000000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000100101) (main:=2) ![⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9248618931175,9248618931191),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010 :=
  adaptiveCornerCheck_split box_1100000010010 false check_11000000100100 check_11000000100101

private def box_1100000010011 : RayRectangle := box_110000001001.half false true

private theorem check_1100000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010011) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7978319795984,7978319795999),
    (9053944576526,9053944576545),
    (9344872755736,9344872755750)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_split box_110000001001 false check_1100000010010 check_1100000010011

private theorem check_11000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private theorem check_11000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000101) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private theorem check_1100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000011) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000001) (main:=2) ![⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted (r:=box_1100001) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted (r:=box_110001) (main:=2) ![⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted (r:=box_11001) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted (r:=box_1101) (main:=2) ![⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def pw583 := cornerPower qLo qHi (4670907/4194304:ℚ) (11859960229833,11859960229850) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (476603/4194304:ℚ) (318418250998,318418251009) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (1620549/4194304:ℚ) (2215205766657,2215205766682) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (2573755/4194304:ℚ) (4611487351589,4611487351616) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw583,pw584,pw585,pw586]⟩

private def pw587 := cornerPower qLo qHi (23822599/16777216:ℚ) (17431752157381,17431752157449) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (1343225/16777216:ℚ) (182799868966,182799868974) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (7045383/16777216:ℚ) (2527911685980,2527911686006) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw587,pw588,pw588,pw589]⟩

private def pw590 := cornerPower qLo qHi (22195529/16777216:ℚ) (15582790253399,15582790253449) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (5418313/16777216:ℚ) (1667293101562,1667293101585) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (11358903/16777216:ℚ) (5389314104440,5389314104466) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw590,pw591,pw592,pw591]⟩

private def pw593 := cornerPower qLo qHi (52860409/33554432:ℚ) (20551375429863,20551375429966) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (2528761/33554432:ℚ) (166087660126,166087660133) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (14248455/33554432:ℚ) (2572896371262,2572896371288) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw593,pw594,pw595,pw594]⟩

private def pw596 := cornerPower (2-qHi) (2-qLo) (32/51:ℚ) (8241153953705,8241153953749) (by decide +kernel)

private def shift_1110 : Fin 3 → ℚ := ![(682403/4194304:ℚ), (-3697925/8388608:ℚ), (-6783119/8388608:ℚ)]

private def mixed_1110 : ℚ := (1808591/4194304:ℚ)

private def form_1110 : CornerBilinear := cornerBilinearOf 2 shift_1110 mixed_1110

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110) (cross:=mixed_1110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110) (ps:=profiles) box_1110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt135 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw596,pw58,pw31,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1111 : RayRectangle := box_111.half true true

private def pw597 := cornerPower qLo qHi (50755841/33554432:ℚ) (19269703690201,19269703690289) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (16353023/33554432:ℚ) (3200744682679,3200744682707) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (424193/33554432:ℚ) (9804958187,9804958191) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw597,pw598,pw599,pw599]⟩

private def pw600 := cornerPower qLo qHi (63526931/33554432:ℚ) (27501998785476,27501998785666) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (3581933/33554432:ℚ) (288402505129,288402505139) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw600,pw601,pw601,pw601]⟩

private def pw602 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private def shift_1111 : Fin 3 → ℚ := ![(2682319/2097152:ℚ), (3208461/2097152:ℚ), (-30098007/16777216:ℚ)]

private def mixed_1111 : ℚ := (-7555879/4194304:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 2 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt138 pt137 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw602,pw16,pw46,pw46] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 12 → Fin 4 → ℚ := ![![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(3883027647/8388608000:ℚ), (1564553393/4194304000:ℚ), (1376473567/8388608000:ℚ)], ![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)], ![(3883027557/8388608000:ℚ), (397823029/1048576000:ℚ), (1322996211/8388608000:ℚ)], ![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3945336203/8388608000:ℚ), (3186223767/8388608000:ℚ), (125704803/838860800:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3962718843/8388608000:ℚ), (19058847/52428800:ℚ), (1376473637/8388608000:ℚ)], ![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)], ![(3976297371/8388608000:ℚ), (609892141/1677721600:ℚ), (340712481/2097152000:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)], ![(3971115041/8388608000:ℚ), (3160304939/8388608000:ℚ), (62859401/419430400:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox11001010Ray2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(3883027647/8388608000:ℚ), (1564553393/4194304000:ℚ), (1376473567/8388608000:ℚ)], ![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)], ![(3883027557/8388608000:ℚ), (397823029/1048576000:ℚ), (1322996211/8388608000:ℚ)], ![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3945336203/8388608000:ℚ), (3186223767/8388608000:ℚ), (125704803/838860800:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3962718843/8388608000:ℚ), (19058847/52428800:ℚ), (1376473637/8388608000:ℚ)], ![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)], ![(3976297371/8388608000:ℚ), (609892141/1677721600:ℚ), (340712481/2097152000:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)], ![(3971115041/8388608000:ℚ), (3160304939/8388608000:ℚ), (62859401/419430400:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001010Ray2.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

