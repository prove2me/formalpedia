-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:54:48.516383+00:00
-- url     : https://prove2.me/submissions/0bc6577d-04c5-4395-9db5-8a684e419558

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip110011Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (263/800:ℚ), (137/800:ℚ), (3/100:ℚ)],![(99303707/500000000:ℚ), (87393653/250000000:ℚ), (225908987/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (263/800:ℚ), (3/16:ℚ), (11/800:ℚ)],![(12448563/62500000:ℚ), (336881191/1000000000:ℚ), (463941801/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)],![(49017887/250000000:ℚ), (337873889/1000000000:ℚ), (466054563/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (279/800:ℚ), (121/800:ℚ), (3/100:ℚ)],![(22433021/125000000:ℚ), (74135027/200000000:ℚ), (449860697/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (73/200:ℚ), (121/800:ℚ), (11/800:ℚ)],![(20378961/125000000:ℚ), (3730897/10000000:ℚ), (115969653/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)],![(163471423/1000000000:ℚ), (184830371/500000000:ℚ), (93373567/200000000:ℚ)]⟩,
  ⟨![(379/800:ℚ), (263/800:ℚ), (3/16:ℚ), (1/100:ℚ)],![(195999293/1000000000:ℚ), (334706083/1000000000:ℚ), (14665457/31250000:ℚ)]⟩,
  ⟨![(379/800:ℚ), (73/200:ℚ), (121/800:ℚ), (1/100:ℚ)],![(79959969/500000000:ℚ), (370344211/1000000000:ℚ), (469735851/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (263/800:ℚ), (121/800:ℚ), (3/100:ℚ)],![(35908293/200000000:ℚ), (177374871/500000000:ℚ), (465708793/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (263/800:ℚ), (137/800:ℚ), (1/100:ℚ)],![(89814079/500000000:ℚ), (335091027/1000000000:ℚ), (97056163/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (279/800:ℚ), (121/800:ℚ), (1/100:ℚ)],![(79918053/500000000:ℚ), (71006169/200000000:ℚ), (485133049/1000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (5059233/33554432:ℚ) (498530178139,498530178152) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (62049631/33554432:ℚ) (26495251536635,26495251536811) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (56705/16777216:ℚ) (1211717768,1211717771) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8445313/16777216:ℚ) (3369117111213,3369117111241) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (25109119/16777216:ℚ) (18947210766454,18947210766538) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1617367/33554432:ℚ) (81789471487,81789471493) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (31937065/33554432:ℚ) (9246871124810,9246871124818) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (35171799/33554432:ℚ) (10774672253183,10774672253191) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1820579/33554432:ℚ) (98665650156,98665650162) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (14956637/33554432:ℚ) (2778506371537,2778506371564) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (18597795/33554432:ℚ) (3924573261283,3924573261311) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (31733853/33554432:ℚ) (9153790681351,9153790681359) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(127743/131072:ℚ), (11518691/16777216:ℚ), (2475331/4194304:ℚ)]

private def mixed_000 : ℚ := (1507877/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 1 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (2884521/33554432:ℚ) (204617703656,204617703664) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (30669911/33554432:ℚ) (8672158825257,8672158825268) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (36438953/33554432:ℚ) (11396382423239,11396382423252) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (374323/33554432:ℚ) (8041838776,8041838779) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (16402893/33554432:ℚ) (3216229225130,3216229225158) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (33928755/33554432:ℚ) (10177389604093,10177389604097) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw26,pw25]⟩

private def pw27 := cornerPower qLo qHi (5119243/33554432:ℚ) (507935009447,507935009460) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (28435189/33554432:ℚ) (7692208842084,7692208842100) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (21896459/33554432:ℚ) (5083771080177,5083771080203) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (11657973/33554432:ℚ) (1871979831159,1871979831183) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(3076943/4194304:ℚ), (9423251/16777216:ℚ), (1896699/8388608:ℚ)]

private def mixed_0010 : ℚ := (-1746989/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 1 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw31,pw32,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def pw33 := cornerPower qLo qHi (8109747/33554432:ℚ) (1053140049680,1053140049699) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (25444685/33554432:ℚ) (6450038357038,6450038357060) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw33,pw34,pw33,pw34]⟩

private def pw35 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0011 : Fin 3 → ℚ := ![(674763/1048576:ℚ), (8667469/16777216:ℚ), (131215/524288:ℚ)]

private def mixed_0011 : ℚ := (-193031/524288:ℚ)

private def form_0011 : CornerBilinear := cornerBilinearOf 1 shift_0011 mixed_0011

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011) (cross:=mixed_0011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011) (ps:=profiles) box_0011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw36,pw37,pw38] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def pw39 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw39,pw39,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw41,pw42,pw42,pw43]⟩

private def gap3Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_01 : Fin 3 → ℚ := ![(6746247/16777216:ℚ), (8667469/16777216:ℚ), (3525051/8388608:ℚ)]

private def mixed_01 : ℚ := (-2059465/4194304:ℚ)

private def form_01 : CornerBilinear := cornerBilinearOf 1 shift_01 mixed_01

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01) (cross:=mixed_01)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01) (ps:=profiles) box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw38,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half true false

private def pw47 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (4449377/33554432:ℚ) (406699432401,406699432412) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (33299359/33554432:ℚ) (9879782997462,9879782997466) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (33809505/33554432:ℚ) (10120752771363,10120752771367) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw48,pw49,pw50,pw48]⟩

private def pw51 := cornerPower qLo qHi (3328987/16777216:ℚ) (770388838350,770388838366) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (15545381/16777216:ℚ) (8861523208388,8861523208398) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (9620443/16777216:ℚ) (4141829424937,4141829424965) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (5059621/16777216:ℚ) (1495772332162,1495772332184) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw47,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_100000 : Fin 3 → ℚ := ![(3076943/4194304:ℚ), (9423251/16777216:ℚ), (292273/1048576:ℚ)]

private def mixed_100000 : ℚ := (26125/1048576:ℚ)

private def form_100000 : CornerBilinear := cornerBilinearOf 1 shift_100000 mixed_100000

private theorem check_100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100000) (cross:=mixed_100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100000) (ps:=profiles) box_100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw59] (by decide +kernel) (gx:=gap1Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_100001 : RayRectangle := box_10000.half true true

private def pw60 := cornerPower qLo qHi (4124831/16777216:ℚ) (1082083006507,1082083006526) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (16846689/16777216:ℚ) (10065711369896,10065711369900) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (16707743/16777216:ℚ) (9934447609077,9934447609080) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw60,pw61,pw62,pw60]⟩

private def pw63 := cornerPower qLo qHi (2161237/8388608:ℚ) (1165405032451,1165405032471) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (8324523/8388608:ℚ) (9879187194984,9879187194988) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (4258389/8388608:ℚ) (3414415739125,3414415739152) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (2033067/8388608:ℚ) (1057779194747,1057779194766) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw67.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_100001 : Fin 3 → ℚ := ![(1091675/2097152:ℚ), (2021077/4194304:ℚ), (1923489/2097152:ℚ)]

private def mixed_100001 : ℚ := (1813311/1048576:ℚ)

private def form_100001 : CornerBilinear := cornerBilinearOf 1 shift_100001 mixed_100001

private theorem check_100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100001) (cross:=mixed_100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100001) (ps:=profiles) box_100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw37,pw37,pw69] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_split box_10000 true check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw70 := cornerPower qLo qHi (11534333/33554432:ℚ) (1840610528324,1840610528348) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (38797315/33554432:ℚ) (12587361524261,12587361524284) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (28311549/33554432:ℚ) (7639264453439,7639264453456) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw70,pw71,pw72,pw70]⟩

private def pw73 := cornerPower qLo qHi (902805/2097152:ℚ) (2629339950173,2629339950199) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (2242923/2097152:ℚ) (11123879290889,11123879290900) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (145771/2097152:ℚ) (146109603727,146109603734) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw73,pw74,pw73,pw75]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw35.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(10508583/8388608:ℚ), (16052175/16777216:ℚ), (-4120889/4194304:ℚ)]

private def mixed_10001 : ℚ := (-2515261/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw77,pw57,pw78] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw79 := cornerPower qLo qHi (1615919/8388608:ℚ) (735060991830,735060991846) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (6772689/8388608:ℚ) (7123794604270,7123794604290) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (3713071/8388608:ℚ) (2747843461752,2747843461779) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (4675537/8388608:ℚ) (3959532865770,3959532865798) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (4088797/16777216:ℚ) (1067138779453,1067138779472) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (14785571/16777216:ℚ) (8184919514729,8184919514743) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (6185949/16777216:ℚ) (2056905100475,2056905100500) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (8494115/16777216:ℚ) (3400026454580,3400026454607) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw47,![pw83,pw84,pw85,pw86]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw35.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(2849871/4194304:ℚ), (8969107/16777216:ℚ), (208047/2097152:ℚ)]

private def mixed_1001000 : ℚ := (-175187/524288:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 1 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw31,pw87,pw44] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw88 := cornerPower qLo qHi (10219471/33554432:ℚ) (1519321984877,1519321984899) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (31723569/33554432:ℚ) (9149089380294,9149089380303) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (14946353/33554432:ℚ) (2775478962196,2775478962223) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw88,pw89,pw88,pw90]⟩

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(2729587/4194304:ℚ), (4588391/8388608:ℚ), (93/524288:ℚ)]

private def mixed_1001001 : ℚ := (-54903/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 1 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw57,pw91,pw18] (by decide +kernel) (gx:=gap7Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def pw92 := cornerPower qLo qHi (9984321/33554432:ℚ) (1464286441535,1464286441557) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (27764415/33554432:ℚ) (7406598830740,7406598830758) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (5790017/33554432:ℚ) (617394250771,617394250786) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (23570111/33554432:ℚ) (5713277961328,5713277961353) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw92,pw93,pw94,pw95]⟩

private def gap8Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_1001010 : Fin 3 → ℚ := ![(2548233/4194304:ℚ), (8667469/16777216:ℚ), (111289/1048576:ℚ)]

private def mixed_1001010 : ℚ := (-10041/32768:ℚ)

private def form_1001010 : CornerBilinear := cornerBilinearOf 1 shift_1001010 mixed_1001010

private theorem check_1001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010) (cross:=mixed_1001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010) (ps:=profiles) box_1001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt7 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw96,pw97,pw45] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1001011 : RayRectangle := box_100101.half true true

private def pw98 := cornerPower qLo qHi (187663/524288:ℚ) (1962472502003,1962472502027) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (467697/524288:ℚ) (8344059775791,8344059775805) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (56591/524288:ℚ) (293509737788,293509737798) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (336625/524288:ℚ) (4954683153959,4954683153985) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_1001011 : Fin 3 → ℚ := ![(2371811/4194304:ℚ), (4409503/8388608:ℚ), (71041/2097152:ℚ)]

private def mixed_1001011 : ℚ := (7883/262144:ℚ)

private def form_1001011 : CornerBilinear := cornerBilinearOf 1 shift_1001011 mixed_1001011

private theorem check_1001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011) (cross:=mixed_1001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011) (ps:=profiles) box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw38,pw59,pw102] (by decide +kernel) (gx:=gap8Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw103 := cornerPower qLo qHi (16209893/33554432:ℚ) (3156456475656,3156456475683) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (34121755/33554432:ℚ) (10269300323712,10269300323717) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (7821285/33554432:ℚ) (994388162494,994388162513) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (8955931/33554432:ℚ) (1232546901043,1232546901063) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw103,pw104,pw105,pw106]⟩

private def shift_100110 : Fin 3 → ℚ := ![(2810271/4194304:ℚ), (5582067/8388608:ℚ), (-124163/262144:ℚ)]

private def mixed_100110 : ℚ := (-95245/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw58,pw18,pw97] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw107 := cornerPower qLo qHi (5501833/16777216:ℚ) (1708210384633,1708210384657) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (15469687/16777216:ℚ) (8793231481733,8793231481743) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3404681/16777216:ℚ) (798336665227,798336665243) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (9178231/16777216:ℚ) (3844162853893,3844162853921) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (8500381/16777216:ℚ) (3404002645464,3404002645492) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (16665443/16777216:ℚ) (9894612732795,9894612732799) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (2208925/16777216:ℚ) (402141434398,402141434409) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (6179683/16777216:ℚ) (2053603773062,2053603773087) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw47,pw3,![pw111,pw112,pw113,pw114]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw67.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110 : Fin 3 → ℚ := ![(1319631/2097152:ℚ), (10993125/16777216:ℚ), (-904733/2097152:ℚ)]

private def mixed_1001110 : ℚ := (-3337/262144:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 1 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw37,pw69,pw44] (by decide +kernel) (gx:=gap9Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def pw115 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (13314423/33554432:ℚ) (2310747013635,2310747013661) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (32822921/33554432:ℚ) (9656676580047,9656676580053) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (4925815/33554432:ℚ) (477854249516,477854249529) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16045705/33554432:ℚ) (3105933405130,3105933405157) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw47,pw115,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (3561121/8388608:ℚ) (2571759953549,2571759953576) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (7973215/8388608:ℚ) (9226593629780,9226593629788) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (415393/8388608:ℚ) (85360754207,85360754213) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (4827487/8388608:ℚ) (4165416861681,4165416861709) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw7,pw115,![pw120,pw121,pw122,pw123]⟩

private def gap10Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw35.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011110 : Fin 3 → ℚ := ![(58561/131072:ℚ), (1154361/2097152:ℚ), (-34225/524288:ℚ)]

private def mixed_10011110 : ℚ := (76705/262144:ℚ)

private def form_10011110 : CornerBilinear := cornerBilinearOf 1 shift_10011110 mixed_10011110

private theorem check_10011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011110) (cross:=mixed_10011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011110) (ps:=profiles) box_10011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt20 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw57,pw56,pw87] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw124 := cornerPower qLo qHi (6982523/16777216:ℚ) (2492257177692,2492257177719) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (16086149/16777216:ℚ) (9355052046273,9355052046280) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1739643/16777216:ℚ) (275413475805,275413475814) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (8746117/16777216:ℚ) (3561285544196,3561285544223) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw55,pw115,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (17017459/33554432:ℚ) (3409302984604,3409302984631) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (33314189/33554432:ℚ) (9886757740912,9886757740916) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (2337395/33554432:ℚ) (146612231718,146612231725) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (14439821/33554432:ℚ) (2627880558105,2627880558132) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw133.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw59.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111110 : Fin 3 → ℚ := ![(-1503825/1048576:ℚ), (588563/1048576:ℚ), (-321335/2097152:ℚ)]

private def mixed_100111110 : ℚ := (316963/65536:ℚ)

private def form_100111110 : CornerBilinear := cornerBilinearOf 1 shift_100111110 mixed_100111110

private theorem check_100111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111110) (cross:=mixed_100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111110) (ps:=profiles) box_100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw57,pw17,pw18] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def pw134 := cornerPower qLo qHi (1082251/2097152:ℚ) (3504590192305,3504590192333) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2063477/2097152:ℚ) (9746692742412,9746692742417) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33675/2097152:ℚ) (14324069945,14324069949) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1014901/2097152:ℚ) (3165264068885,3165264068912) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw134,pw135,pw136,pw137]⟩

private def gap14Cap : ℚ := 4*(pw132.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw132 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100111111 : Fin 3 → ℚ := ![(826495/1048576:ℚ), (717/1024:ℚ), (-243595/524288:ℚ)]

private def mixed_100111111 : ℚ := (-19119/131072:ℚ)

private def form_100111111 : CornerBilinear := cornerBilinearOf 1 shift_100111111 mixed_100111111

private theorem check_100111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111111) (cross:=mixed_100111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111111) (ps:=profiles) box_100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw57,pw67,pw91] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_10011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_split box_10011111 false check_100111110 check_100111111

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def pw138 := cornerPower qLo qHi (14452833/33554432:ℚ) (2631634791702,2631634791728) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (19101599/33554432:ℚ) (4094407925220,4094407925248) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2324383/33554432:ℚ) (145320736223,145320736231) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (35878815/33554432:ℚ) (11119972287907,11119972287918) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (9183945/16777216:ℚ) (3847956712026,3847956712053) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (11787575/16777216:ℚ) (5715214000901,5715214000926) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (3398967/16777216:ℚ) (796214126640,796214126656) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (15981879/16777216:ℚ) (9259123557383,9259123557391) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw142,pw143,pw144,pw145]⟩

private def gap15Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10100 : Fin 3 → ℚ := ![(1022761/4194304:ℚ), (8667469/16777216:ℚ), (293619/4194304:ℚ)]

private def mixed_10100 : ℚ := (-3593/524288:ℚ)

private def form_10100 : CornerBilinear := cornerBilinearOf 1 shift_10100 mixed_10100

private theorem check_10100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100) (cross:=mixed_10100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100) (ps:=profiles) box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt20 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw96,pw35,pw58] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10101 : RayRectangle := box_1010.half false true

private def pw146 := cornerPower qLo qHi (22329637/33554432:ℚ) (5244094270508,5244094270534) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (19613403/33554432:ℚ) (4269643311953,4269643311981) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (44779227/33554432:ℚ) (15799310016479,15799310016531) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw146,pw147,pw147,pw148]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10101 : Fin 3 → ℚ := ![(4700725/8388608:ℚ), (3006133/8388608:ℚ), (553111/4194304:ℚ)]

private def mixed_10101 : ℚ := (-34233/262144:ℚ)

private def form_10101 : CornerBilinear := cornerBilinearOf 1 shift_10101 mixed_10101

private theorem check_10101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101) (cross:=mixed_10101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101) (ps:=profiles) box_10101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt9 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw102,pw91,pw150] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half false false

private def box_10110000 : RayRectangle := box_1011000.half true false

private def pw151 := cornerPower qLo qHi (1680553/4194304:ℚ) (2346608851682,2346608851708) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3562327/4194304:ℚ) (7719421518961,7719421518977) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (107689/4194304:ℚ) (30139446596,30139446601) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (3038039/4194304:ℚ) (5997907378122,5997907378146) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (4126493/8388608:ℚ) (3248322389752,3248322389779) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (7407843/8388608:ℚ) (8211358010343,8211358010357) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (67811/8388608:ℚ) (4826593315,4826593318) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (5310691/8388608:ℚ) (4845329771656,4845329771683) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw47,pw115,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def shift_10110000 : Fin 3 → ℚ := ![(289769/262144:ℚ), (1154361/2097152:ℚ), (-34225/524288:ℚ)]

private def mixed_10110000 : ℚ := (-103437/32768:ℚ)

private def form_10110000 : CornerBilinear := cornerBilinearOf 1 shift_10110000 mixed_10110000

private theorem check_10110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000) (cross:=mixed_10110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000) (ps:=profiles) box_10110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt25 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw38,pw67,pw159] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10110001 : RayRectangle := box_1011000.half true true

private def pw160 := cornerPower qLo qHi (19158495/33554432:ℚ) (4113754324299,4113754324327) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (31173153/33554432:ℚ) (8898771995668,8898771995678) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1813025/33554432:ℚ) (98017575923,98017575930) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (18590241/33554432:ℚ) (3922047016925,3922047016953) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw47,pw3,![pw160,pw161,pw162,pw163]⟩

private def shift_10110001 : Fin 3 → ℚ := ![(-1421363/2097152:ℚ), (717/1024:ℚ), (-243595/524288:ℚ)]

private def mixed_10110001 : ℚ := (419009/262144:ℚ)

private def form_10110001 : CornerBilinear := cornerBilinearOf 1 shift_10110001 mixed_10110001

private theorem check_10110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110001) (cross:=mixed_10110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110001) (ps:=profiles) box_10110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw57,pw133,pw87] (by decide +kernel) (gx:=gap4Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 true check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half false true

private def pw164 := cornerPower qLo qHi (15767081/33554432:ℚ) (3020887346014,3020887346042) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (26175959/33554432:ℚ) (6746306833885,6746306833906) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1010135/33554432:ℚ) (38786880440,38786880445) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw164,pw165,pw166,pw165]⟩

private def pw167 := cornerPower qLo qHi (20555263/33554432:ℚ) (4599148342314,4599148342341) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (29776385/33554432:ℚ) (8275141742802,8275141742815) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (4610561/33554432:ℚ) (430297155516,430297155528) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (21387777/33554432:ℚ) (4897859321987,4897859322013) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_1011001 : Fin 3 → ℚ := ![(-575697/1048576:ℚ), (12295409/16777216:ℚ), (-305707/524288:ℚ)]

private def mixed_1011001 : ℚ := (925889/524288:ℚ)

private def form_1011001 : CornerBilinear := cornerBilinearOf 1 shift_1011001 mixed_1011001

private theorem check_1011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011001) (cross:=mixed_1011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011001) (ps:=profiles) box_1011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw31,pw17,pw45] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 false check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private def pw172 := cornerPower qLo qHi (22747211/33554432:ℚ) (5400374524923,5400374524948) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (27584437/33554432:ℚ) (7330646032210,7330646032228) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (10807221/33554432:ℚ) (1660128152580,1660128152603) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw172,pw173,pw174,pw173]⟩

private def shift_101101 : Fin 3 → ℚ := ![(592317/2097152:ℚ), (8807987/16777216:ℚ), (-1002739/4194304:ℚ)]

private def mixed_101101 : ℚ := (408861/1048576:ℚ)

private def form_101101 : CornerBilinear := cornerBilinearOf 1 shift_101101 mixed_101101

private theorem check_101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101101) (cross:=mixed_101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101101) (ps:=profiles) box_101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt30 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw96,pw78,pw38] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def pw175 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw175,pw176,pw176,pw177]⟩

private def pw178 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw179 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw180 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(4200765/8388608:ℚ), (3488245/8388608:ℚ), (-411113/4194304:ℚ)]

private def mixed_10111 : ℚ := (14131/131072:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 1 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt37 pt31 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw179,pw102,pw180] (by decide +kernel) (gx:=gap17Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw181 := cornerPower qLo qHi (18761515/33554432:ℚ) (3979472601952,3979472601980) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (48347349/33554432:ℚ) (17840669529454,17840669529527) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw181,pw182,pw181,pw181]⟩

private def pw183 := cornerPower qLo qHi (11261789/16777216:ℚ) (5316467503403,5316467503428) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (22292643/16777216:ℚ) (15690992341662,15690992341712) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (2873181/16777216:ℚ) (610032587487,610032587501) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw183,pw184,pw185,pw185]⟩

private def shift_1100 : Fin 3 → ℚ := ![(6329577/8388608:ℚ), (8352003/16777216:ℚ), (-270803/4194304:ℚ)]

private def mixed_1100 : ℚ := (-212879/1048576:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 1 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt39 pt15 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw150,pw179,pw44] (by decide +kernel) (gx:=gap1Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half false false

private def pw186 := cornerPower qLo qHi (25575475/33554432:ℚ) (6502665611843,6502665611865) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (41533389/33554432:ℚ) (14023059557882,14023059557917) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (409651/33554432:ℚ) (9277573232,9277573236) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw186,pw187,pw188,pw188]⟩

private def shift_11010 : Fin 3 → ℚ := ![(3716175/4194304:ℚ), (1181847/2097152:ℚ), (-1131929/4194304:ℚ)]

private def mixed_11010 : ℚ := (-321721/524288:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 1 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt40 pt21 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw180,pw76,pw68] (by decide +kernel) (gx:=gap7Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def pw189 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (20582085/33554432:ℚ) (4608663811710,4608663811737) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (38138171/33554432:ℚ) (12250102348666,12250102348686) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (3804869/33554432:ℚ) (317365937373,317365937383) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (4583739/33554432:ℚ) (426336339511,426336339523) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw189,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (5513961/8388608:ℚ) (5142547243137,5142547243163) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (9166103/8388608:ℚ) (11508344834291,11508344834305) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (271081/8388608:ℚ) (43397972915,43397972920) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (1826071/8388608:ℚ) (892240287824,892240287842) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw47,pw189,![pw194,pw195,pw196,pw197]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw198 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_1101100 : Fin 3 → ℚ := ![(2672063/2097152:ℚ), (10461529/16777216:ℚ), (-385917/1048576:ℚ)]

private def mixed_1101100 : ℚ := (-341445/262144:ℚ)

private def form_1101100 : CornerBilinear := cornerBilinearOf 1 shift_1101100 mixed_1101100

private theorem check_1101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101100) (cross:=mixed_1101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101100) (ps:=profiles) box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt42 pt23 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw198,pw35,pw59] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def box_110110100 : RayRectangle := box_11011010.half false false

private def pw199 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (19555201/33554432:ℚ) (4249579276382,4249579276409) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (34970751/33554432:ℚ) (10677217962330,10677217962338) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2777985/33554432:ℚ) (192769749301,192769749309) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (9804927/33554432:ℚ) (1422806287699,1422806287720) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw47,pw199,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (10146023/16777216:ℚ) (4506154375159,4506154375186) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (17116953/16777216:ℚ) (10322849000561,10322849000566) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (708839/16777216:ℚ) (66372541557,66372541562) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (5582617/16777216:ℚ) (1748134531490,1748134531513) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw55,pw199,![pw204,pw205,pw206,pw207]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110110100 : Fin 3 → ℚ := ![(3912471/1048576:ℚ), (982625/1048576:ℚ), (-1897583/2097152:ℚ)]

private def mixed_110110100 : ℚ := (-180037/32768:ℚ)

private def form_110110100 : CornerBilinear := cornerBilinearOf 1 shift_110110100 mixed_110110100

private theorem check_110110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110100) (cross:=mixed_110110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110100) (ps:=profiles) box_110110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt44 pt27 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw20,pw17,pw76] (by decide +kernel) (gx:=gap12Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_110110101 : RayRectangle := box_11011010.half false true

private def pw208 := cornerPower qLo qHi (10589139/16777216:ℚ) (4822037555423,4822037555449) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (16673837/16777216:ℚ) (9902512855998,9902512856002) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (103379/16777216:ℚ) (3138897159,3138897162) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (6188077/16777216:ℚ) (2058026711391,2058026711416) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw7,pw199,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_110110101 : Fin 3 → ℚ := ![(3100719/1048576:ℚ), (1863781/2097152:ℚ), (-882555/1048576:ℚ)]

private def mixed_110110101 : ℚ := (-587675/131072:ℚ)

private def form_110110101 : CornerBilinear := cornerBilinearOf 1 shift_110110101 mixed_110110101

private theorem check_110110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110101) (cross:=mixed_110110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110101) (ps:=profiles) box_110110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt45 pt28 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw37,pw212,pw16] (by decide +kernel) (gx:=gap14Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011010 :=
  adaptiveCornerCheck_split box_11011010 false check_110110100 check_110110101

private def box_11011011 : RayRectangle := box_1101101.half true true

private def pw213 := cornerPower qLo qHi (12224465/16777216:ℚ) (6054572041659,6054572041683) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (17135663/16777216:ℚ) (10340738768092,10340738768097) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (358447/16777216:ℚ) (22523980642,22523980646) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (4552751/16777216:ℚ) (1265331545122,1265331545143) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw7,pw189,![pw213,pw214,pw215,pw216]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw171.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011011 : Fin 3 → ℚ := ![(540515/262144:ℚ), (5976099/8388608:ℚ), (-293375/524288:ℚ)]

private def mixed_11011011 : ℚ := (-770009/262144:ℚ)

private def form_11011011 : CornerBilinear := cornerBilinearOf 1 shift_11011011 mixed_11011011

private theorem check_11011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011011) (cross:=mixed_11011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011011) (ps:=profiles) box_11011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt43 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw58,pw212,pw59] (by decide +kernel) (gx:=gap10Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def pw217 := cornerPower qLo qHi (7400617/8388608:ℚ) (8198666414683,8198666414697) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (9376599/8388608:ℚ) (11930030774906,11930030774923) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (987991/8388608:ℚ) (337030984670,337030984681) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw217,pw218,pw219,pw219]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw159.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw220 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_110111 : Fin 3 → ℚ := ![(807903/4194304:ℚ), (1947225/4194304:ℚ), (-479617/2097152:ℚ)]

private def mixed_110111 : ℚ := (-40037/262144:ℚ)

private def form_110111 : CornerBilinear := cornerBilinearOf 1 shift_110111 mixed_110111

private theorem check_110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111) (cross:=mixed_110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111) (ps:=profiles) box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt41 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw220,pw67,pw68] (by decide +kernel) (gx:=gap8Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_11011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def box_111000000 : RayRectangle := box_11100000.half false false

private def pw221 := cornerPower qLo qHi (9133329/16777216:ℚ) (3814397902440,3814397902468) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (16032495/16777216:ℚ) (9305644744132,9305644744139) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (303855/16777216:ℚ) (17334467869,17334467873) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (8692463/16777216:ℚ) (3526720906391,3526720906418) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (21546751/33554432:ℚ) (4955685956320,4955685956347) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (32979201/33554432:ℚ) (9729652038242,9729652038247) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1521921/33554432:ℚ) (74272542424,74272542430) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (14104833/33554432:ℚ) (2531912741211,2531912741237) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw55,pw199,![pw225,pw226,pw227,pw228]⟩

private def gap22Cap : ℚ := 4*(pw132.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw132 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_111000000 : Fin 3 → ℚ := ![(-1115371/524288:ℚ), (1863781/2097152:ℚ), (-882555/1048576:ℚ)]

private def mixed_111000000 : ℚ := (582169/131072:ℚ)

private def form_111000000 : CornerBilinear := cornerBilinearOf 1 shift_111000000 mixed_111000000

private theorem check_111000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000000) (cross:=mixed_111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000000) (ps:=profiles) box_111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt46 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw57,pw133,pw18] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_111000001 : RayRectangle := box_11100000.half false true

private def pw229 := cornerPower qLo qHi (10781065/16777216:ℚ) (4961293332818,4961293332844) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (16481911/16777216:ℚ) (9722461771103,9722461771108) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (1801847/16777216:ℚ) (291184458021,291184458030) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (8093303/16777216:ℚ) (3149272420848,3149272420875) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw47,pw199,![pw229,pw230,pw231,pw232]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw133.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111000001 : Fin 3 → ℚ := ![(-3349093/1048576:ℚ), (16028599/16777216:ℚ), (-2059399/2097152:ℚ)]

private def mixed_111000001 : ℚ := (438229/65536:ℚ)

private def form_111000001 : CornerBilinear := cornerBilinearOf 1 shift_111000001 mixed_111000001

private theorem check_111000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000001) (cross:=mixed_111000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000001) (ps:=profiles) box_111000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt34 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw57,pw67,pw44] (by decide +kernel) (gx:=gap23Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_split box_11100000 false check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def pw233 := cornerPower qLo qHi (25307549/33554432:ℚ) (6395027294215,6395027294238) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (33412707/33554432:ℚ) (9933138147028,9933138147031) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (1955427/33554432:ℚ) (110497044734,110497044740) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (10344035/33554432:ℚ) (1548778127198,1548778127221) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw55,pw189,![pw233,pw234,pw235,pw236]⟩

private def shift_111000010 : Fin 3 → ℚ := ![(3130833/1048576:ℚ), (5976099/8388608:ℚ), (-293375/524288:ℚ)]

private def mixed_111000010 : ℚ := (-245073/65536:ℚ)

private def form_111000010 : CornerBilinear := cornerBilinearOf 1 shift_111000010 mixed_111000010

private theorem check_111000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000010) (cross:=mixed_111000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000010) (ps:=profiles) box_111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt50 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw37,pw133,pw76] (by decide +kernel) (gx:=gap22Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw237 := cornerPower qLo qHi (25351639/33554432:ℚ) (6412694692193,6412694692215) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (33368617/33554432:ℚ) (9912371507404,9912371507408) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (4008489/33554432:ℚ) (344703289898,344703289908) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (12397097/33554432:ℚ) (2063549240737,2063549240762) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw47,pw189,![pw237,pw238,pw239,pw240]⟩

private def shift_111000011 : Fin 3 → ℚ := ![(73547/65536:ℚ), (13906279/16777216:ℚ), (-1634935/2097152:ℚ)]

private def mixed_111000011 : ℚ := (-28711/131072:ℚ)

private def form_111000011 : CornerBilinear := cornerBilinearOf 1 shift_111000011 mixed_111000011

private theorem check_111000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000011) (cross:=mixed_111000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000011) (ps:=profiles) box_111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw57,pw67,pw16] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw241 := cornerPower qLo qHi (11409037/16777216:ℚ) (5427063359283,5427063359308) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (15853939/16777216:ℚ) (9141918002420,9141918002429) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (3271027/16777216:ℚ) (749238240201,749238240217) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (9562483/16777216:ℚ) (4102349354428,4102349354456) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw15,pw199,![pw241,pw242,pw243,pw244]⟩

private def shift_11100010 : Fin 3 → ℚ := ![(1071/16384:ℚ), (9193325/16777216:ℚ), (-447307/2097152:ℚ)]

private def mixed_11100010 : ℚ := (17603/32768:ℚ)

private def form_11100010 : CornerBilinear := cornerBilinearOf 1 shift_11100010 mixed_11100010

private theorem check_11100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100010) (cross:=mixed_11100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100010) (ps:=profiles) box_11100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt51 pt36 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw57,pw56,pw87] (by decide +kernel) (gx:=gap5Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw245 := cornerPower qLo qHi (6377987/8388608:ℚ) (6477083916913,6477083916935) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (8302077/8388608:ℚ) (9837000350396,9837000350401) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (2010621/8388608:ℚ) (1039329275885,1039329275904) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (4107773/8388608:ℚ) (3224997163847,3224997163875) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw189,![pw245,pw246,pw247,pw248]⟩

private def shift_11100011 : Fin 3 → ℚ := ![(-4636967/2097152:ℚ), (10448375/8388608:ℚ), (-348499/262144:ℚ)]

private def mixed_11100011 : ℚ := (1095635/262144:ℚ)

private def form_11100011 : CornerBilinear := cornerBilinearOf 1 shift_11100011 mixed_11100011

private theorem check_11100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100011) (cross:=mixed_11100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100011) (ps:=profiles) box_11100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw57,pw35,pw91] (by decide +kernel) (gx:=gap5Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def pw249 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (27108419/33554432:ℚ) (7131157633555,7131157633575) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (35806141/33554432:ℚ) (11084293817144,11084293817155) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (2251709/33554432:ℚ) (138185462142,138185462149) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (6446013/33554432:ℚ) (731879873108,731879873124) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw7,pw249,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (27821497/33554432:ℚ) (7430748404334,7430748404351) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (35093063/33554432:ℚ) (10736467509644,10736467509652) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (3635783/33554432:ℚ) (295304709046,295304709056) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (7830087/33554432:ℚ) (996162438154,996162438172) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw55,pw249,![pw254,pw255,pw256,pw257]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw159.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111001000 : Fin 3 → ℚ := ![(-683289/1048576:ℚ), (2071305/4194304:ℚ), (-562337/2097152:ℚ)]

private def mixed_111001000 : ℚ := (145541/131072:ℚ)

private def form_111001000 : CornerBilinear := cornerBilinearOf 1 shift_111001000 mixed_111001000

private theorem check_111001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001000) (cross:=mixed_111001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001000) (ps:=profiles) box_111001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt56 pt52 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw58,pw67,pw69] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_111001001 : RayRectangle := box_11100100.half false true

private def pw258 := cornerPower qLo qHi (28461509/33554432:ℚ) (7703496851610,7703496851626) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (34453051/33554432:ℚ) (10427780366540,10427780366546) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (5092923/33554432:ℚ) (503802125149,503802125162) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (9287227/33554432:ℚ) (1305589797498,1305589797519) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw47,pw249,![pw258,pw259,pw260,pw261]⟩

private def shift_111001001 : Fin 3 → ℚ := ![(2290009/524288:ℚ), (3021913/16777216:ℚ), (89563/1048576:ℚ)]

private def mixed_111001001 : ℚ := (-297961/65536:ℚ)

private def form_111001001 : CornerBilinear := cornerBilinearOf 1 shift_111001001 mixed_111001001

private theorem check_111001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001001) (cross:=mixed_111001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001001) (ps:=profiles) box_111001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt57 pt53 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw20,pw17,pw59] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100100 :=
  adaptiveCornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def pw262 := cornerPower qLo qHi (30844211/33554432:ℚ) (8750402962269,8750402962280) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (36264653/33554432:ℚ) (11310102633174,11310102633186) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (6904525/33554432:ℚ) (816092248195,816092248212) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw262,pw263,pw264,pw264]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw36.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw265 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_11100101 : Fin 3 → ℚ := ![(-35367/2097152:ℚ), (1781785/4194304:ℚ), (-396897/2097152:ℚ)]

private def mixed_11100101 : ℚ := (111347/262144:ℚ)

private def form_11100101 : CornerBilinear := cornerBilinearOf 1 shift_11100101 mixed_11100101

private theorem check_11100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100101) (cross:=mixed_11100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100101) (ps:=profiles) box_11100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt48 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw265,pw56,pw68] (by decide +kernel) (gx:=gap4Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw266 := cornerPower qLo qHi (7336327/8388608:ℚ) (8086068200258,8086068200273) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (8392313/8388608:ℚ) (10007001214744,10007001214747) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (2100857/8388608:ℚ) (1114223967475,1114223967495) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (3149433/8388608:ℚ) (2116731509910,2116731509935) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw15,pw249,![pw266,pw267,pw268,pw269]⟩

private def shift_11100110 : Fin 3 → ℚ := ![(6277783/2097152:ℚ), (2952083/8388608:ℚ), (-72307/524288:ℚ)]

private def mixed_11100110 : ℚ := (-361745/131072:ℚ)

private def form_11100110 : CornerBilinear := cornerBilinearOf 1 shift_11100110 mixed_11100110

private theorem check_11100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100110) (cross:=mixed_11100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100110) (ps:=profiles) box_11100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt58 pt55 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw37,pw68,pw16] (by decide +kernel) (gx:=gap5Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def pw270 := cornerPower qLo qHi (31930805/33554432:ℚ) (9243998570634,9243998570642) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (35178059/33554432:ℚ) (10777711916046,10777711916054) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (10012235/33554432:ℚ) (1470780308959,1470780308981) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw270,pw271,pw272,pw272]⟩

private def pw273 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_11100111 : Fin 3 → ℚ := ![(1316459/1048576:ℚ), (4458855/16777216:ℚ), (-82755/2097152:ℚ)]

private def mixed_11100111 : ℚ := (-202795/262144:ℚ)

private def form_11100111 : CornerBilinear := cornerBilinearOf 1 shift_11100111 mixed_11100111

private theorem check_11100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100111) (cross:=mixed_11100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100111) (ps:=profiles) box_11100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw58,pw69,pw273] (by decide +kernel) (gx:=gap5Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw274 := cornerPower qLo qHi (12457083/16777216:ℚ) (6238192056397,6238192056420) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (14805893/16777216:ℚ) (8202757108489,8202757108503) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (6417285/16777216:ℚ) (2180150474461,2180150474487) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (12708741/16777216:ℚ) (6439112257076,6439112257098) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw3,pw199,![pw274,pw275,pw276,pw277]⟩

private def shift_1110100 : Fin 3 → ℚ := ![(404733/1048576:ℚ), (7848569/16777216:ℚ), (-261515/2097152:ℚ)]

private def mixed_1110100 : ℚ := (5991/32768:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 1 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt54 pt37 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw38,pw273,pw179] (by decide +kernel) (gx:=gap6Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def pw278 := cornerPower qLo qHi (2989593/4194304:ℚ) (5847021531304,5847021531328) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (3826151/4194304:ℚ) (8644969883554,8644969883565) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (1204711/4194304:ℚ) (1384534320219,1384534320241) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (2777575/4194304:ℚ) (5203565765148,5203565765174) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw115,pw199,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (13048955/16777216:ℚ) (6714452336596,6714452336617) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (16311173/16777216:ℚ) (9563314894649,9563314894654) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (5825413/16777216:ℚ) (1870161206783,1870161206807) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (10019717/16777216:ℚ) (4417568132990,4417568133017) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw115,pw189,![pw282,pw283,pw284,pw285]⟩

private def shift_11101010 : Fin 3 → ℚ := ![(-782529/1048576:ℚ), (3688233/4194304:ℚ), (-811069/1048576:ℚ)]

private def mixed_11101010 : ℚ := (128177/65536:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 1 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw57,pw59,pw149] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half false true

private def pw286 := cornerPower qLo qHi (13535431/16777216:ℚ) (7115504918446,7115504918465) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (15824697/16777216:ℚ) (9115206901341,9115206901349) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (7436089/16777216:ℚ) (2753679389756,2753679389783) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (11630393/16777216:ℚ) (5594896286862,5594896286887) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw189,![pw286,pw287,pw288,pw289]⟩

private def shift_11101011 : Fin 3 → ℚ := ![(244345/524288:ℚ), (3562809/8388608:ℚ), (-9839/131072:ℚ)]

private def mixed_11101011 : ℚ := (12235/131072:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 1 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt62 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw57,pw97,pw45] (by decide +kernel) (gx:=gap13Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw290 := cornerPower qLo qHi (7378743/8388608:ℚ) (8160291561351,8160291561365) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (8349897/8388608:ℚ) (9926957347501,9926957347505) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (3107017/8388608:ℚ) (2071726093285,2071726093310) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (4155593/8388608:ℚ) (3284704171662,3284704171690) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw115,pw249,![pw290,pw291,pw292,pw293]⟩

private def shift_11101100 : Fin 3 → ℚ := ![(-493299/1048576:ℚ), (638529/524288:ℚ), (-642201/524288:ℚ)]

private def mixed_11101100 : ℚ := (208149/131072:ℚ)

private def form_11101100 : CornerBilinear := cornerBilinearOf 1 shift_11101100 mixed_11101100

private theorem check_11101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101100) (cross:=mixed_11101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101100) (ps:=profiles) box_11101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt60 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw37,pw59,pw171] (by decide +kernel) (gx:=gap11Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def box_111011010 : RayRectangle := box_11101101.half true false

private def pw294 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (27559275/33554432:ℚ) (7320050412153,7320050412172) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (33258133/33554432:ℚ) (9860403415378,9860403415382) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (12286613/33554432:ℚ) (2034477014055,2034477014080) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (18578069/33554432:ℚ) (3917977662407,3917977662435) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw115,pw294,![pw295,pw296,pw297,pw298]⟩

private def pw299 := cornerPower qLo qHi (14073003/16777216:ℚ) (7568588160933,7568588160950) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (16335701/16777216:ℚ) (9586118069688,9586118069694) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (7947093/16777216:ℚ) (3059576256662,3059576256689) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (11092821/16777216:ℚ) (5190596633150,5190596633176) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw3,pw294,![pw299,pw300,pw301,pw302]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw159.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011010 : Fin 3 → ℚ := ![(-877613/524288:ℚ), (12519249/8388608:ℚ), (-392863/262144:ℚ)]

private def mixed_111011010 : ℚ := (386221/131072:ℚ)

private def form_111011010 : CornerBilinear := cornerBilinearOf 1 shift_111011010 mixed_111011010

private theorem check_111011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011010) (cross:=mixed_111011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011010) (ps:=profiles) box_111011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw57,pw16,pw102] (by decide +kernel) (gx:=gap13Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_111011011 : RayRectangle := box_11101101.half true true

private def pw303 := cornerPower qLo qHi (29572287/33554432:ℚ) (8185421829227,8185421829241) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (33342273/33554432:ℚ) (9899970991105,9899970991109) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (16565057/33554432:ℚ) (3266771205081,3266771205108) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (20759361/33554432:ℚ) (4671737174904,4671737174931) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw249,![pw303,pw304,pw305,pw306]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw178.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011011 : Fin 3 → ℚ := ![(-5371987/2097152:ℚ), (37049419/16777216:ℚ), (-2495369/1048576:ℚ)]

private def mixed_111011011 : ℚ := (66177/16384:ℚ)

private def form_111011011 : CornerBilinear := cornerBilinearOf 1 shift_111011011 mixed_111011011

private theorem check_111011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011011) (cross:=mixed_111011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011011) (ps:=profiles) box_111011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt66 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw57,pw16,pw149] (by decide +kernel) (gx:=gap13Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_11101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101101 :=
  adaptiveCornerCheck_split box_11101101 true check_111011010 check_111011011

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw307 := cornerPower qLo qHi (16457781/16777216:ℚ) (9699911127048,9699911127053) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (17096651/16777216:ℚ) (10303449961313,10303449961318) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (6610891/16777216:ℚ) (2285315822499,2285315822524) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw115,pw0,![pw307,pw308,pw309,pw309]⟩

private def shift_11101110 : Fin 3 → ℚ := ![(7633139/2097152:ℚ), (-5541587/16777216:ℚ), (1141841/2097152:ℚ)]

private def mixed_11101110 : ℚ := (-815093/262144:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 1 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw20,pw273,pw16] (by decide +kernel) (gx:=gap11Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw310 := cornerPower qLo qHi (33486379/33554432:ℚ) (9967873855671,9967873855674) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (33622485/33554432:ℚ) (10032164280917,10032164280920) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (16845269/33554432:ℚ) (3354788888788,3354788888816) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw310,pw311,pw312,pw312]⟩

private def shift_11101111 : Fin 3 → ℚ := ![(5634351/2097152:ℚ), (454777/16777216:ℚ), (59267/524288:ℚ)]

private def mixed_11101111 : ℚ := (-256751/131072:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 1 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt70 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw37,pw18,pw171] (by decide +kernel) (gx:=gap13Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw313 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw189,![pw313,pw314,pw314,pw315]⟩

private def pw316 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(4251487/8388608:ℚ), (1703607/4194304:ℚ), (-165041/2097152:ℚ)]

private def mixed_11110 : ℚ := (200735/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt65 pt38 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw38,pw179,pw316] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw317 := cornerPower qLo qHi (3497641/4194304:ℚ) (7498437064687,7498437064704) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (3842391/4194304:ℚ) (8703199628958,8703199628969) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (2269527/4194304:ℚ) (3777909837412,3777909837440) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (3318103/4194304:ℚ) (6897604687720,6897604687740) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw199,pw189,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower qLo qHi (30118677/33554432:ℚ) (8426419347369,8426419347382) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (32795883/33554432:ℚ) (9644071681518,9644071681524) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (20212971/33554432:ℚ) (4478354497737,4478354497765) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (24407275/33554432:ℚ) (6038230493311,6038230493334) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw199,pw249,![pw321,pw322,pw323,pw324]⟩

private def shift_11111000 : Fin 3 → ℚ := ![(-498185/1048576:ℚ), (534031/524288:ℚ), (-1859777/2097152:ℚ)]

private def mixed_11111000 : ℚ := (90969/65536:ℚ)

private def form_11111000 : CornerBilinear := cornerBilinearOf 1 shift_11111000 mixed_11111000

private theorem check_11111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111000) (cross:=mixed_11111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111000) (ps:=profiles) box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt69 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw57,pw171,pw178] (by decide +kernel) (gx:=gap19Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw325 := cornerPower qLo qHi (7210345/8388608:ℚ) (7867093374655,7867093374671) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (7469719/8388608:ℚ) (8320332017445,8320332017459) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (5372567/8388608:ℚ) (4935111635741,4935111635768) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw189,pw189,![pw325,pw326,pw327,pw326]⟩

private def pw328 := cornerPower qLo qHi (3871641/4194304:ℚ) (8808441150526,8808441150537) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (3992679/4194304:ℚ) (9248875224654,9248875224662) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (2944103/4194304:ℚ) (5706637944688,5706637944712) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (3468391/4194304:ℚ) (7399290977518,7399290977536) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw189,pw249,![pw328,pw329,pw330,pw331]⟩

private def shift_11111001 : Fin 3 → ℚ := ![(601047/1048576:ℚ), (190521/524288:ℚ), (-34701/1048576:ℚ)]

private def mixed_11111001 : ℚ := (5801/262144:ℚ)

private def form_11111001 : CornerBilinear := cornerBilinearOf 1 shift_11111001 mixed_11111001

private theorem check_11111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111001) (cross:=mixed_11111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111001) (ps:=profiles) box_11111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw57,pw102,pw96] (by decide +kernel) (gx:=gap20Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw332 := cornerPower qLo qHi (16791557/16777216:ℚ) (10013551491061,10013551491064) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (16762875/16777216:ℚ) (9986455283262,9986455283265) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (10471419/16777216:ℚ) (4737349419278,4737349419305) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw199,pw0,![pw332,pw333,pw334,pw334]⟩

private def shift_11111010 : Fin 3 → ℚ := ![(-1596823/2097152:ℚ), (29379473/16777216:ℚ), (-451945/262144:ℚ)]

private def mixed_11111010 : ℚ := (449655/262144:ℚ)

private def form_11111010 : CornerBilinear := cornerBilinearOf 1 shift_11111010 mixed_11111010

private theorem check_11111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111010) (cross:=mixed_11111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111010) (ps:=profiles) box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt74 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw171,pw159] (by decide +kernel) (gx:=gap19Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def box_111110110 : RayRectangle := box_11111011.half true false

private def pw335 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (31541537/33554432:ℚ) (9066021619786,9066021619795) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (33470175/33554432:ℚ) (9960229971519,9960229971523) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (20887263/33554432:ℚ) (4717439888781,4717439888807) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (22984415/33554432:ℚ) (5489902215889,5489902215915) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw199,pw335,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (16018887/16777216:ℚ) (9293129169118,9293129169126) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16486969/16777216:ℚ) (9727191164859,9727191164864) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (12292665/16777216:ℚ) (6108196694244,6108196694268) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (13341241/16777216:ℚ) (6954384852968,6954384852988) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw189,pw335,![pw340,pw341,pw342,pw343]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw36.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110110 : Fin 3 → ℚ := ![(-3772295/2097152:ℚ), (17962907/8388608:ℚ), (-1082677/524288:ℚ)]

private def mixed_111110110 : ℚ := (179107/65536:ℚ)

private def form_111110110 : CornerBilinear := cornerBilinearOf 1 shift_111110110 mixed_111110110

private theorem check_111110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110110) (cross:=mixed_111110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110110) (ps:=profiles) box_111110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt78 pt76 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw57,pw159,pw179] (by decide +kernel) (gx:=gap20Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_111110111 : RayRectangle := box_11111011.half true true

private def pw344 := cornerPower qLo qHi (8393607/8388608:ℚ) (10009446869403,10009446869406) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (8383609/8388608:ℚ) (9990556423152,9990556423155) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (6286457/8388608:ℚ) (6330377888094,6330377888116) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw189,pw0,![pw344,pw345,pw346,pw346]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw31.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110111 : Fin 3 → ℚ := ![(-2986465/1048576:ℚ), (3513109/1048576:ℚ), (-219851/65536:ℚ)]

private def mixed_111110111 : ℚ := (504923/131072:ℚ)

private def form_111110111 : CornerBilinear := cornerBilinearOf 1 shift_111110111 mixed_111110111

private theorem check_111110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110111) (cross:=mixed_111110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110111) (ps:=profiles) box_111110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt77 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw57,pw159,pw178] (by decide +kernel) (gx:=gap20Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_11111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_split box_11111011 true check_111110110 check_111110111

private theorem check_1111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw347 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw249,![pw347,pw348,pw348,pw349]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(972985/2097152:ℚ), (3735663/8388608:ℚ), (-69141/524288:ℚ)]

private def mixed_1111110 : ℚ := (5041/32768:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 1 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt72 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw38,pw96,pw58] (by decide +kernel) (gx:=gap21Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw350 := cornerPower qLo qHi (33679935/33554432:ℚ) (10059346867953,10059346867956) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (31331777/33554432:ℚ) (8970647789973,8970647789983) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (33428929/33554432:ℚ) (9940782836754,9940782836757) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw335,![pw350,pw351,pw351,pw352]⟩

private def shift_11111110 : Fin 3 → ℚ := ![(482107/1048576:ℚ), (938345/2097152:ℚ), (-140813/1048576:ℚ)]

private def mixed_11111110 : ℚ := (41581/262144:ℚ)

private def form_11111110 : CornerBilinear := cornerBilinearOf 1 shift_11111110 mixed_11111110

private theorem check_11111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111110) (cross:=mixed_11111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111110) (ps:=profiles) box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt79 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw57,pw31,pw37] (by decide +kernel) (gx:=gap21Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def pw353 := cornerPower qLo qHi (32853539/33554432:ℚ) (9670957780918,9670957780923) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (32158173/33554432:ℚ) (9348543023397,9348543023405) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (27963869/33554432:ℚ) (7491107776639,7491107776657) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (30061021/33554432:ℚ) (8400867201034,8400867201047) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw249,pw335,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (34002479/33554432:ℚ) (10212462546089,10212462546094) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (33106385/33554432:ℚ) (9789190550275,9789190550280) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (28912081/33554432:ℚ) (7897681578806,7897681578822) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw249,pw0,![pw357,pw358,pw359,pw359]⟩

private def shift_111111110 : Fin 3 → ℚ := ![(-4534323/2097152:ℚ), (23789051/8388608:ℚ), (-1407181/524288:ℚ)]

private def mixed_111111110 : ℚ := (193857/65536:ℚ)

private def form_111111110 : CornerBilinear := cornerBilinearOf 1 shift_111111110 mixed_111111110

private theorem check_111111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111110) (cross:=mixed_111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111110) (ps:=profiles) box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt80 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw57,pw36,pw96] (by decide +kernel) (gx:=gap24Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_111111111 : RayRectangle := box_11111111.half false true

private def pw360 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw360,pw361,pw361,pw361]⟩

private def shift_111111111 : Fin 3 → ℚ := ![(-641789/2097152:ℚ), (5082591/4194304:ℚ), (-992885/1048576:ℚ)]

private def mixed_111111111 : ℚ := (127503/131072:ℚ)

private def form_111111111 : CornerBilinear := cornerBilinearOf 1 shift_111111111 mixed_111111111

private theorem check_111111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111111) (cross:=mixed_111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111111) (ps:=profiles) box_111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt82 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw57,pw38,pw57] (by decide +kernel) (gx:=gap25Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_11111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_split box_11111111 false check_111111110 check_111111111

private theorem check_1111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 true check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (263/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (263/800:ℚ), (3/16:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (279/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (121/800:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (263/800:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (73/200:ℚ), (121/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (137/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (121/800:ℚ), (1/100:ℚ)]]

def coeffs : Fin 11 → Fin 3 → ℚ := ![![(99303707/500000000:ℚ), (87393653/250000000:ℚ), (225908987/500000000:ℚ)], ![(12448563/62500000:ℚ), (336881191/1000000000:ℚ), (463941801/1000000000:ℚ)], ![(49017887/250000000:ℚ), (337873889/1000000000:ℚ), (466054563/1000000000:ℚ)], ![(22433021/125000000:ℚ), (74135027/200000000:ℚ), (449860697/1000000000:ℚ)], ![(20378961/125000000:ℚ), (3730897/10000000:ℚ), (115969653/250000000:ℚ)], ![(163471423/1000000000:ℚ), (184830371/500000000:ℚ), (93373567/200000000:ℚ)], ![(195999293/1000000000:ℚ), (334706083/1000000000:ℚ), (14665457/31250000:ℚ)], ![(79959969/500000000:ℚ), (370344211/1000000000:ℚ), (469735851/1000000000:ℚ)], ![(35908293/200000000:ℚ), (177374871/500000000:ℚ), (465708793/1000000000:ℚ)], ![(89814079/500000000:ℚ), (335091027/1000000000:ℚ), (97056163/200000000:ℚ)], ![(79918053/500000000:ℚ), (71006169/200000000:ℚ), (485133049/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 11, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamThinStrip110011Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip100101Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)],![(11498911/100000000:ℚ), (443548539/1000000000:ℚ), (441462351/1000000000:ℚ)]⟩,
  ⟨![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(95341261/1000000000:ℚ), (451590919/1000000000:ℚ), (22653391/50000000:ℚ)]⟩,
  ⟨![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(2978373/31250000:ℚ), (445628211/1000000000:ℚ), (459063853/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)],![(87306257/1000000000:ℚ), (45046359/100000000:ℚ), (462230153/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)],![(87529831/1000000000:ℚ), (447725433/1000000000:ℚ), (14523273/31250000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)],![(3735461/62500000:ℚ), (23591987/50000000:ℚ), (117098221/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)],![(59844901/1000000000:ℚ), (117336649/250000000:ℚ), (470808503/1000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1150787/33554432:ℚ) (47689013685,47689013689) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (65958077/33554432:ℚ) (29188728158981,29188728159195) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (11149753/33554432:ℚ) (1744294375793,1744294375817) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (22404679/33554432:ℚ) (5272054368585,5272054368611) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (44704185/33554432:ℚ) (15757365813060,15757365813112) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (19293089/33554432:ℚ) (4159654278058,4159654278085) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14261343/33554432:ℚ) (2576585925537,2576585925564) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (47815775/33554432:ℚ) (17530770503661,17530770503731) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(3176387/4194304:ℚ), (1555795/16777216:ℚ), (2136545/33554432:ℚ)]

private def mixed_0 : ℚ := (-6816807/33554432:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 1 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (14951237/33554432:ℚ) (2776916564814,2776916564841) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (26991803/33554432:ℚ) (7082596828628,7082596828647) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (40117061/33554432:ℚ) (13272726647218,13272726647247) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (7592501/16777216:ℚ) (2846045748662,2846045748689) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (9184715/16777216:ℚ) (3848468065569,3848468065597) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (4883711/8388608:ℚ) (4242569823043,4242569823071) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (5602049/8388608:ℚ) (5273366122754,5273366122779) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (2786559/8388608:ℚ) (1743422397201,1743422397224) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (3504897/8388608:ℚ) (2507702468402,2507702468429) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(12741967/16777216:ℚ), (796107/8388608:ℚ), (-77769/2097152:ℚ)]

private def mixed_1000 : ℚ := (-274179/2097152:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 1 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw31 := cornerPower qLo qHi (19716555/33554432:ℚ) (4305288617120,4305288617147) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (30615093/33554432:ℚ) (8647604402167,8647604402178) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (36493771/33554432:ℚ) (11423567734594,11423567734607) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (4121367/8388608:ℚ) (3241929197561,3241929197588) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (6364393/8388608:ℚ) (6455216813900,6455216813922) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (6218519/8388608:ℚ) (6222289646416,6222289646439) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (72937/8388608:ℚ) (5417528439,5417528442) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (10235105/16777216:ℚ) (4569022666670,4569022666697) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (14930719/16777216:ℚ) (8312636852737,8312636852751) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1846497/16777216:ℚ) (302703501253,302703501263) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw38,pw39,pw38,pw40]⟩

private def pw41 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw41.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw42.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(6073801/8388608:ℚ), (1961683/16777216:ℚ), (495069/2097152:ℚ)]

private def mixed_10010 : ℚ := (24393/65536:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 1 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw44,pw45,pw13] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw46 := cornerPower qLo qHi (23123857/33554432:ℚ) (5542784845920,5542784845945) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (27207791/33554432:ℚ) (7172634316365,7172634316384) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (6346641/33554432:ℚ) (714078036469,714078036485) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (10430575/33554432:ℚ) (1569365232349,1569365232372) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw46,pw47,pw48,pw49]⟩

private def gap5Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_10011 : Fin 3 → ℚ := ![(4943503/8388608:ℚ), (831385/16777216:ℚ), (605291/4194304:ℚ)]

private def mixed_10011 : ℚ := (395729/2097152:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 1 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw51,pw52,pw53] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def pw54 := cornerPower qLo qHi (7051579/8388608:ℚ) (7594308603166,7594308603183) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (5531333/8388608:ℚ) (5168250209391,5168250209417) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (9725637/8388608:ℚ) (12641517732154,12641517732177) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw54,pw55,pw55,pw56]⟩

private def gap6Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(12669129/16777216:ℚ), (796107/8388608:ℚ), (449753/8388608:ℚ)]

private def mixed_101 : ℚ := (-243593/2097152:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 1 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt10 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw28,pw14,pw58] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw59 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (3143915/4194304:ℚ) (6332569385475,6332569385498) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (4196117/4194304:ℚ) (10006851912214,10006851912217) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (4192491/4194304:ℚ) (9993149820081,9993149820084) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw59,![pw60,pw61,pw62,pw60]⟩

private def pw63 := cornerPower qLo qHi (25612721/33554432:ℚ) (6517681507886,6517681507908) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (33107535/33554432:ℚ) (9789729509942,9789729509946) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (17224113/33554432:ℚ) (3475155279035,3475155279063) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (8835505/33554432:ℚ) (1206382103443,1206382103463) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw59,![pw63,pw64,pw65,pw66]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw41.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(7050445/8388608:ℚ), (5253865/16777216:ℚ), (-655953/4194304:ℚ)]

private def mixed_11000 : ℚ := (146127/1048576:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 1 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt12 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw69,pw52] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw70 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw70,pw71,pw70,pw70]⟩

private def pw72 := cornerPower qLo qHi (15655539/16777216:ℚ) (8961256544282,8961256544292) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (17898893/16777216:ℚ) (11080194737883,11080194737894) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (7266931/16777216:ℚ) (2655057824110,2655057824136) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw72,pw73,pw74,pw74]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw52.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_11001 : Fin 3 → ℚ := ![(10114273/8388608:ℚ), (9985231/16777216:ℚ), (-2233075/4194304:ℚ)]

private def mixed_11001 : ℚ := (-364511/1048576:ℚ)

private def form_11001 : CornerBilinear := cornerBilinearOf 1 shift_11001 mixed_11001

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001) (cross:=mixed_11001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001) (ps:=profiles) box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw75,pw76,pw51] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw77 := cornerPower qLo qHi (10791995/16777216:ℚ) (4969267790079,4969267790105) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (14373829/16777216:ℚ) (7826612894472,7826612894488) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (6597691/16777216:ℚ) (2278087702051,2278087702077) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1790917/16777216:ℚ) (288389871380,288389871390) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (26737179/33554432:ℚ) (6976993534141,6976993534161) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (31983077/33554432:ℚ) (9267994963063,9267994963071) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (9959963/33554432:ℚ) (1458628505678,1458628505700) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1571355/33554432:ℚ) (78132381216,78132381222) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw17,pw59,![pw81,pw82,pw83,pw84]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_110100 : Fin 3 → ℚ := ![(387735/524288:ℚ), (1101795/4194304:ℚ), (-969563/4194304:ℚ)]

private def mixed_110100 : ℚ := (-5339/524288:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 1 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt13 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw76,pw43,pw85] (by decide +kernel) (gx:=gap10Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half true false

private def pw86 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (23719185/33554432:ℚ) (5770656114167,5770656114191) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (30806767/33554432:ℚ) (8733572294002,8733572294013) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (11136273/33554432:ℚ) (1740953119463,1740953119487) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1446639/33554432:ℚ) (68534380421,68534380426) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw17,pw86,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (25150829/33554432:ℚ) (6332373448149,6332373448171) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (29375123/33554432:ℚ) (8099093314822,8099093314836) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (4179309/33554432:ℚ) (368273907321,368273907332) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (8403603/33554432:ℚ) (1114260744424,1114260744444) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw86,![pw91,pw92,pw93,pw94]⟩

private def gap11Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw41.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw97 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_1101010 : Fin 3 → ℚ := ![(2221545/4194304:ℚ), (1761247/16777216:ℚ), (17545/524288:ℚ)]

private def mixed_1101010 : ℚ := (108223/524288:ℚ)

private def form_1101010 : CornerBilinear := cornerBilinearOf 1 shift_1101010 mixed_1101010

private theorem check_1101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101010) (cross:=mixed_1101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101010) (ps:=profiles) box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt10 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw44,pw96,pw97] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1101011 : RayRectangle := box_110101.half true true

private def box_11010110 : RayRectangle := box_1101011.half false false

private def pw98 := cornerPower qLo qHi (12171843/16777216:ℚ) (6013315533152,6013315533175) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (15091133/16777216:ℚ) (8454634095935,8454634095948) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (3783235/16777216:ℚ) (943531887127,943531887145) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (2508221/16777216:ℚ) (491863626559,491863626572) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw27,pw86,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (6720827/8388608:ℚ) (7037527801852,7037527801872) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (7959237/8388608:ℚ) (9200969498652,9200969498661) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1477947/8388608:ℚ) (638100488736,638100488751) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (619205/8388608:ℚ) (160713205101,160713205108) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw27,pw59,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw106.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw43.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_11010110 : Fin 3 → ℚ := ![(-919209/2097152:ℚ), (2115279/16777216:ℚ), (17951/1048576:ℚ)]

private def mixed_11010110 : ℚ := (119593/65536:ℚ)

private def form_11010110 : CornerBilinear := cornerBilinearOf 1 shift_11010110 mixed_11010110

private theorem check_11010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010110) (cross:=mixed_11010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010110) (ps:=profiles) box_11010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt17 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw107,pw108,pw109] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11010111 : RayRectangle := box_1101011.half false true

private def pw110 := cornerPower qLo qHi (27475809/33554432:ℚ) (7284943725549,7284943725568) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (31244447/33554432:ℚ) (8931050368856,8931050368865) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2309985/33554432:ℚ) (143896595693,143896595700) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (6078623/33554432:ℚ) (666876633363,666876633378) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw59,![pw110,pw111,pw112,pw113]⟩

private def gap15Cap : ℚ := 4*(pw95.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11010111 : Fin 3 → ℚ := ![(216799/2097152:ℚ), (3251287/16777216:ℚ), (-56957/524288:ℚ)]

private def mixed_11010111 : ℚ := (107321/131072:ℚ)

private def form_11010111 : CornerBilinear := cornerBilinearOf 1 shift_11010111 mixed_11010111

private theorem check_11010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010111) (cross:=mixed_11010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010111) (ps:=profiles) box_11010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt19 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw107,pw42,pw85] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101011 :=
  adaptiveCornerCheck_split box_1101011 false check_11010110 check_11010111

private theorem check_110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_split box_110101 true check_1101010 check_1101011

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def pw114 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (29160365/33554432:ℚ) (8005446186683,8005446186698) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (33754195/33554432:ℚ) (10094523347209,10094523347212) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16577453/33554432:ℚ) (3270646648291,3270646648319) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (12383149/33554432:ℚ) (2059870638693,2059870638718) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw12,pw114,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (29484007/33554432:ℚ) (8146726552760,8146726552775) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (33430553/33554432:ℚ) (9941548273506,9941548273509) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8512487/33554432:ℚ) (1137229852947,1137229852967) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (4318183/33554432:ℚ) (387857297148,387857297159) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw17,pw114,![pw119,pw120,pw121,pw122]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw52.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_1101100 : Fin 3 → ℚ := ![(-867525/2097152:ℚ), (591651/16777216:ℚ), (37785/524288:ℚ)]

private def mixed_1101100 : ℚ := (50051/32768:ℚ)

private def form_1101100 : CornerBilinear := cornerBilinearOf 1 shift_1101100 mixed_1101100

private theorem check_1101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101100) (cross:=mixed_1101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101100) (ps:=profiles) box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt23 pt17 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw68,pw123,pw124] (by decide +kernel) (gx:=gap10Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_1101101 : RayRectangle := box_110110.half true true

private def pw125 := cornerPower qLo qHi (16049529/16777216:ℚ) (9321320045781,9321320045789) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (17504903/16777216:ℚ) (10696123568041,10696123568049) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (3466617/16777216:ℚ) (821477053934,821477053951) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw125,pw126,pw127,pw127]⟩

private def pw128 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw128.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101101 : Fin 3 → ℚ := ![(1780257/1048576:ℚ), (4262645/8388608:ℚ), (-982237/2097152:ℚ)]

private def mixed_1101101 : ℚ := (-232169/262144:ℚ)

private def form_1101101 : CornerBilinear := cornerBilinearOf 1 shift_1101101 mixed_1101101

private theorem check_1101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101101) (cross:=mixed_1101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101101) (ps:=profiles) box_1101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt15 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw69,pw41,pw53] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def box_11011100 : RayRectangle := box_1101110.half true false

private def pw129 := cornerPower qLo qHi (3719917/4194304:ℚ) (8267633321529,8267633321542) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (4144403/4194304:ℚ) (9812089105578,9812089105582) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (574189/4194304:ℚ) (427777956938,427777956950) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (49901/4194304:ℚ) (8905521978,8905521981) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw27,pw114,![pw129,pw130,pw131,pw132]⟩

private def shift_11011100 : Fin 3 → ℚ := ![(2726223/2097152:ℚ), (7779147/16777216:ℚ), (-227019/524288:ℚ)]

private def mixed_11011100 : ℚ := (-8075/16384:ℚ)

private def form_11011100 : CornerBilinear := cornerBilinearOf 1 shift_11011100 mixed_11011100

private theorem check_11011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011100) (cross:=mixed_11011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011100) (ps:=profiles) box_11011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt24 pt21 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw76,pw97,pw109] (by decide +kernel) (gx:=gap13Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11011101 : RayRectangle := box_1101110.half true true

private def pw133 := cornerPower qLo qHi (32618597/33554432:ℚ) (9561573035233,9561573035239) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (34490267/33554432:ℚ) (10445639074701,10445639074707) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (3258469/33554432:ℚ) (248228100846,248228100856) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw133,pw134,pw135,pw135]⟩

private def pw136 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_11011101 : Fin 3 → ℚ := ![(3531293/2097152:ℚ), (264589/524288:ℚ), (-1006319/2097152:ℚ)]

private def mixed_11011101 : ℚ := (-122105/131072:ℚ)

private def form_11011101 : CornerBilinear := cornerBilinearOf 1 shift_11011101 mixed_11011101

private theorem check_11011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011101) (cross:=mixed_11011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011101) (ps:=profiles) box_11011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw136,pw85,pw137] (by decide +kernel) (gx:=gap13Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_split box_1101110 true check_11011100 check_11011101

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw138 := cornerPower qLo qHi (26976663/33554432:ℚ) (7076301270593,7076301270613) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (31743593/33554432:ℚ) (9158244116202,9158244116211) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (3907991/33554432:ℚ) (331106588782,331106588793) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (4480617/33554432:ℚ) (411234611635,411234611647) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw95,pw59,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (30236153/33554432:ℚ) (8478571257005,8478571257018) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (32678407/33554432:ℚ) (9589375906802,9589375906808) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2973177/33554432:ℚ) (214674669348,214674669356) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1221127/33554432:ℚ) (52390953748,52390953753) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw95,pw114,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw147 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw147.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw148 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_110111100 : Fin 3 → ℚ := ![(3255993/1048576:ℚ), (5782455/8388608:ℚ), (-193225/262144:ℚ)]

private def mixed_110111100 : ℚ := (-191731/65536:ℚ)

private def form_110111100 : CornerBilinear := cornerBilinearOf 1 shift_110111100 mixed_110111100

private theorem check_110111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111100) (cross:=mixed_110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111100) (ps:=profiles) box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt26 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw76,pw148,pw109] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def pw149 := cornerPower qLo qHi (30236605/33554432:ℚ) (8478772145686,8478772145698) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (32677955/33554432:ℚ) (9589165681427,9589165681433) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (876477/33554432:ℚ) (30973445144,30973445148) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3317827/33554432:ℚ) (255433161052,255433161061) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw114,![pw149,pw150,pw151,pw152]⟩

private def gap19Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110111101 : Fin 3 → ℚ := ![(-1221367/524288:ℚ), (5866183/16777216:ℚ), (-165911/524288:ℚ)]

private def mixed_110111101 : ℚ := (249347/65536:ℚ)

private def form_110111101 : CornerBilinear := cornerBilinearOf 1 shift_110111101 mixed_110111101

private theorem check_110111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111101) (cross:=mixed_110111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111101) (ps:=profiles) box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt22 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw76,pw106,pw148] (by decide +kernel) (gx:=gap19Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw153 := cornerPower qLo qHi (32959455/33554432:ℚ) (9720420390242,9720420390247) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (34149409/33554432:ℚ) (10282494715228,10282494715233) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1502175/33554432:ℚ) (72751013752,72751013757) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw95,pw0,![pw153,pw154,pw155,pw155]⟩

private def shift_110111110 : Fin 3 → ℚ := ![(-189977/524288:ℚ), (4175647/16777216:ℚ), (-490191/2097152:ℚ)]

private def mixed_110111110 : ℚ := (135959/131072:ℚ)

private def form_110111110 : CornerBilinear := cornerBilinearOf 1 shift_110111110 mixed_110111110

private theorem check_110111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111110) (cross:=mixed_110111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111110) (ps:=profiles) box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw68,pw109,pw106] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def box_1101111110 : RayRectangle := box_110111111.half true false

private def box_11011111100 : RayRectangle := box_1101111110.half false false

private def pw156 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (15889419/16777216:ℚ) (9174365919918,9174365919926) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (16616437/16777216:ℚ) (9848536564924,9848536564928) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (1209355/16777216:ℚ) (154778122942,154778122950) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (160779/16777216:ℚ) (6320743023,6320743027) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw95,pw156,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (15118227/16777216:ℚ) (8478705034449,8478705034461) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (16339053/16777216:ℚ) (9589235911396,9589235911402) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (962451/16777216:ℚ) (107775647285,107775647292) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1134701/16777216:ℚ) (139910372103,139910372110) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw146,pw114,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (3987775/4194304:ℚ) (9230876658541,9230876658549) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (4138689/4194304:ℚ) (9790656077502,9790656077507) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (186687/4194304:ℚ) (72085936492,72085936497) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (75457/4194304:ℚ) (17151545048,17151545052) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw146,pw156,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw170 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw170.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw128.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_11011111100 : Fin 3 → ℚ := ![(2246841/524288:ℚ), (11583759/16777216:ℚ), (-740231/1048576:ℚ)]

private def mixed_11011111100 : ℚ := (-123061/32768:ℚ)

private def form_11011111100 : CornerBilinear := cornerBilinearOf 1 shift_11011111100 mixed_11011111100

private theorem check_11011111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111100) (cross:=mixed_11011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111100) (ps:=profiles) box_11011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw76,pw171,pw171] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11011111101 : RayRectangle := box_1101111110.half false true

private def pw172 := cornerPower qLo qHi (15988453/16777216:ℚ) (9265160860431,9265160860438) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (16517403/16777216:ℚ) (9755665855309,9755665855313) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (259813/16777216:ℚ) (13524596962,13524596966) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (788763/16777216:ℚ) (78619269779,78619269784) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw156,![pw172,pw173,pw174,pw175]⟩

private def gap22Cap : ℚ := 4*(pw169.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw169 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111101 : Fin 3 → ℚ := ![(1567907/524288:ℚ), (10904825/16777216:ℚ), (-691725/1048576:ℚ)]

private def mixed_11011111101 : ℚ := (-74555/32768:ℚ)

private def form_11011111101 : CornerBilinear := cornerBilinearOf 1 shift_11011111101 mixed_11011111101

private theorem check_11011111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111101) (cross:=mixed_11011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111101) (ps:=profiles) box_11011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt30 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw76,pw147,pw106] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111110 :=
  adaptiveCornerCheck_split box_1101111110 false check_11011111100 check_11011111101

private def box_1101111111 : RayRectangle := box_110111111.half true true

private def box_11011111110 : RayRectangle := box_1101111111.half false false

private def pw176 := cornerPower qLo qHi (259231/262144:ℚ) (9824448896708,9824448896712) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (265057/262144:ℚ) (10176695959033,10176695959038) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (5279/262144:ℚ) (20507947939,20507947943) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw146,pw0,![pw176,pw177,pw178,pw178]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw44.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111110 : Fin 3 → ℚ := ![(1882191/524288:ℚ), (5423439/16777216:ℚ), (-329543/1048576:ℚ)]

private def mixed_11011111110 : ℚ := (-98751/32768:ℚ)

private def form_11011111110 : CornerBilinear := cornerBilinearOf 1 shift_11011111110 mixed_11011111110

private theorem check_11011111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111110) (cross:=mixed_11011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111110) (ps:=profiles) box_11011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt31 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw68,pw171,pw147] (by decide +kernel) (gx:=gap20Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_11011111111 : RayRectangle := box_1101111111.half false true

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw0,pw0,pw3,pw3]⟩

private def shift_11011111111 : Fin 3 → ℚ := ![(153811/16384:ℚ), (264475/524288:ℚ), (-264475/524288:ℚ)]

private def mixed_11011111111 : ℚ := (-149079/16384:ℚ)

private def form_11011111111 : CornerBilinear := cornerBilinearOf 1 shift_11011111111 mixed_11011111111

private theorem check_11011111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111111) (cross:=mixed_11011111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111111) (ps:=profiles) box_11011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw68,pw147,pw147] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111111 :=
  adaptiveCornerCheck_split box_1101111111 false check_11011111110 check_11011111111

private theorem check_110111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111 :=
  adaptiveCornerCheck_split box_110111111 true check_1101111110 check_1101111111

private theorem check_11011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_split box_11011111 false check_110111110 check_110111111

private theorem check_1101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw179 := cornerPower qLo qHi (25075203/33554432:ℚ) (6302221035771,6302221035793) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (25256445/33554432:ℚ) (6374571819883,6374571819906) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (90621/33554432:ℚ) (849161834,849161837) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (16867837/33554432:ℚ) (3361915276080,3361915276108) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (14887389/16777216:ℚ) (8274433908698,8274433908712) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (14472739/16777216:ℚ) (7912145744720,7912145744736) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (1889827/16777216:ℚ) (314038919071,314038919082) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (6084131/16777216:ℚ) (2003503918455,2003503918480) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw17,pw59,![pw183,pw184,pw185,pw186]⟩

private def shift_111000 : Fin 3 → ℚ := ![(734551/1048576:ℚ), (2357263/16777216:ℚ), (-9853/262144:ℚ)]

private def mixed_111000 : ℚ := (-347623/1048576:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 1 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt22 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw44,pw137,pw123] (by decide +kernel) (gx:=gap2Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw187 := cornerPower qLo qHi (26517907/33554432:ℚ) (6886522251122,6886522251143) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (23813741/33554432:ℚ) (5807160018399,5807160018423) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (7036525/33554432:ℚ) (840958691566,840958691583) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw187,pw188,pw189,pw188]⟩

private def pw190 := cornerPower qLo qHi (30919285/33554432:ℚ) (8784183914844,8784183914855) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (27800971/33554432:ℚ) (7422061167842,7422061167859) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (11023755/33554432:ℚ) (1713155917010,1713155917034) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (19412363/33554432:ℚ) (4200486606839,4200486606867) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw12,pw59,![pw190,pw191,pw192,pw193]⟩

private def shift_111001 : Fin 3 → ℚ := ![(1077603/2097152:ℚ), (3140261/16777216:ℚ), (-200867/1048576:ℚ)]

private def mixed_111001 : ℚ := (298197/1048576:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 1 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw128,pw108,pw50] (by decide +kernel) (gx:=gap4Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw194 := cornerPower qLo qHi (28919829/33554432:ℚ) (7901036350029,7901036350045) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (29800427/33554432:ℚ) (8285734172537,8285734172550) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (440299/33554432:ℚ) (10401526947,10401526951) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (8828907/33554432:ℚ) (1204954558021,1204954558041) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw27,pw59,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (15628787/16777216:ℚ) (8936998321935,8936998321945) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (15828493/16777216:ℚ) (9118672727625,9118672727633) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1148429/16777216:ℚ) (142602689385,142602689392) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (3245581/16777216:ℚ) (740021359047,740021359063) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw27,pw114,![pw198,pw199,pw200,pw201]⟩

private def gap24Cap : ℚ := 4*(pw95.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11101000 : Fin 3 → ℚ := ![(-942587/1048576:ℚ), (5866183/16777216:ℚ), (-165911/524288:ℚ)]

private def mixed_11101000 : ℚ := (423051/262144:ℚ)

private def form_11101000 : CornerBilinear := cornerBilinearOf 1 shift_11101000 mixed_11101000

private theorem check_11101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000) (cross:=mixed_11101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000) (ps:=profiles) box_11101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt30 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw76,pw171,pw85] (by decide +kernel) (gx:=gap24Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def box_1110100100 : RayRectangle := box_111010010.half true false

private def pw202 := cornerPower qLo qHi (30774711/33554432:ℚ) (8719172976643,8719172976654) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (32139849/33554432:ℚ) (9340101526835,9340101526843) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (682569/33554432:ℚ) (20838773467,20838773471) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (4876873/33554432:ℚ) (470350947993,470350948006) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw95,pw114,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (8055575/8388608:ℚ) (9378107189454,9378107189461) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (8197353/8388608:ℚ) (9641055854497,9641055854502) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (333033/8388608:ℚ) (60137639095,60137639100) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (857321/8388608:ℚ) (269166520157,269166520167) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw95,pw156,![pw206,pw207,pw208,pw209]⟩

private def gap25Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100100 : Fin 3 → ℚ := ![(-1793749/524288:ℚ), (10904825/16777216:ℚ), (-691725/1048576:ℚ)]

private def mixed_1110100100 : ℚ := (36589/8192:ℚ)

private def form_1110100100 : CornerBilinear := cornerBilinearOf 1 shift_1110100100 mixed_1110100100

private theorem check_1110100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100100) (cross:=mixed_1110100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100100) (ps:=profiles) box_1110100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt35 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw76,pw147,pw109] (by decide +kernel) (gx:=gap25Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1110100101 : RayRectangle := box_111010010.half true true

private def box_11101001010 : RayRectangle := box_1110100101.half false false

private def pw210 := cornerPower qLo qHi (32071873/33554432:ℚ) (9308810951723,9308810951730) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (32939839/33554432:ℚ) (9711252722626,9711252722631) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (433983/33554432:ℚ) (10166032371,10166032374) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (2531135/33554432:ℚ) (166334860148,166334860155) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw146,pw156,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (16832699/16777216:ℚ) (10052466090866,10052466090869) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (16721733/16777216:ℚ) (9947635306650,9947635306654) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (468805/16777216:ℚ) (34466717218,34466717223) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw146,pw0,![pw214,pw215,pw216,pw216]⟩

private def gap26Cap : ℚ := 4*(pw169.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw169 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11101001010 : Fin 3 → ℚ := ![(334653/262144:ℚ), (264475/524288:ℚ), (-264475/524288:ℚ)]

private def mixed_11101001010 : ℚ := (-15999/32768:ℚ)

private def form_11101001010 : CornerBilinear := cornerBilinearOf 1 shift_11101001010 mixed_11101001010

private theorem check_11101001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001010) (cross:=mixed_11101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001010) (ps:=profiles) box_11101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw76,pw170,pw171] (by decide +kernel) (gx:=gap26Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_11101001011 : RayRectangle := box_1110100101.half false true

private def pw217 := cornerPower qLo qHi (4209201/4194304:ℚ) (10056351904675,10056351904678) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (4179407/4194304:ℚ) (9943765052024,9943765052027) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (247247/4194304:ℚ) (112523398718,112523398724) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw95,pw0,![pw217,pw218,pw219,pw219]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw170.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101001011 : Fin 3 → ℚ := ![(-879697/262144:ℚ), (2722975/4194304:ℚ), (-343583/524288:ℚ)]

private def mixed_11101001011 : ℚ := (142217/32768:ℚ)

private def form_11101001011 : CornerBilinear := cornerBilinearOf 1 shift_11101001011 mixed_11101001011

private theorem check_11101001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001011) (cross:=mixed_11101001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001011) (ps:=profiles) box_11101001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw76,pw147,pw106] (by decide +kernel) (gx:=gap27Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1110100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100101 :=
  adaptiveCornerCheck_split box_1110100101 false check_11101001010 check_11101001011

private theorem check_111010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010010 :=
  adaptiveCornerCheck_split box_111010010 true check_1110100100 check_1110100101

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw220 := cornerPower qLo qHi (33687011/33554432:ℚ) (10062696769475,10062696769479) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (33421853/33554432:ℚ) (9937447973346,9937447973349) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (4061725/33554432:ℚ) (351987287059,351987287070) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw220,pw221,pw222,pw222]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw147.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010011 : Fin 3 → ℚ := ![(-2720507/1048576:ℚ), (10063867/16777216:ℚ), (-1271205/2097152:ℚ)]

private def mixed_111010011 : ℚ := (117365/32768:ℚ)

private def form_111010011 : CornerBilinear := cornerBilinearOf 1 shift_111010011 mixed_111010011

private theorem check_111010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010011) (cross:=mixed_111010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010011) (ps:=profiles) box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt48 pt43 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw76,pw106,pw137] (by decide +kernel) (gx:=gap28Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_11101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw223 := cornerPower qLo qHi (34155321/33554432:ℚ) (10285316284449,10285316284454) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (32953543/33554432:ℚ) (9717657041755,9717657041760) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (7787719/33554432:ℚ) (987632769575,987632769593) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw223,pw224,pw225,pw225]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw106.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110101 : Fin 3 → ℚ := ![(41143/1048576:ℚ), (4173799/16777216:ℚ), (-959517/4194304:ℚ)]

private def mixed_1110101 : ℚ := (386639/524288:ℚ)

private def form_1110101 : CornerBilinear := cornerBilinearOf 1 shift_1110101 mixed_1110101

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101) (cross:=mixed_1110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101) (ps:=profiles) box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt49 pt39 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw76,pw42,pw124] (by decide +kernel) (gx:=gap29Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def pw226 := cornerPower qLo qHi (2203923/2097152:ℚ) (10818875095002,10818875095010) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1990381/2097152:ℚ) (9205160171962,9205160171970) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (941805/2097152:ℚ) (2811627637140,2811627637167) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw226,pw227,pw228,pw228]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_111011 : Fin 3 → ℚ := ![(2938617/4194304:ℚ), (699877/8388608:ℚ), (-223299/4194304:ℚ)]

private def mixed_111011 : ℚ := (9265/262144:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 1 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt50 pt41 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw76,pw229,pw13] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw71,pw70,pw70,pw70]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw41.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_1111 : Fin 3 → ℚ := ![(6737231/8388608:ℚ), (655547/16777216:ℚ), (-319221/8388608:ℚ)]

private def mixed_1111 : ℚ := (-4629/524288:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 1 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt51 pt11 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw107,pw51,pw230] (by decide +kernel) (gx:=gap30Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 7 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)]]

def coeffs : Fin 7 → Fin 3 → ℚ := ![![(11498911/100000000:ℚ), (443548539/1000000000:ℚ), (441462351/1000000000:ℚ)], ![(95341261/1000000000:ℚ), (451590919/1000000000:ℚ), (22653391/50000000:ℚ)], ![(2978373/31250000:ℚ), (445628211/1000000000:ℚ), (459063853/1000000000:ℚ)], ![(87306257/1000000000:ℚ), (45046359/100000000:ℚ), (462230153/1000000000:ℚ)], ![(87529831/1000000000:ℚ), (447725433/1000000000:ℚ), (14523273/31250000:ℚ)], ![(3735461/62500000:ℚ), (23591987/50000000:ℚ), (117098221/250000000:ℚ)], ![(59844901/1000000000:ℚ), (117336649/250000000:ℚ), (470808503/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 7, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamThinStrip100101Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (263/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (263/800:ℚ), (3/16:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (279/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (121/800:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (263/800:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (73/200:ℚ), (121/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (137/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (121/800:ℚ), (1/100:ℚ)]]
      let A : Fin 11 → Fin 3 → ℚ := ![![(99303707/500000000:ℚ), (87393653/250000000:ℚ), (225908987/500000000:ℚ)], ![(12448563/62500000:ℚ), (336881191/1000000000:ℚ), (463941801/1000000000:ℚ)], ![(49017887/250000000:ℚ), (337873889/1000000000:ℚ), (466054563/1000000000:ℚ)], ![(22433021/125000000:ℚ), (74135027/200000000:ℚ), (449860697/1000000000:ℚ)], ![(20378961/125000000:ℚ), (3730897/10000000:ℚ), (115969653/250000000:ℚ)], ![(163471423/1000000000:ℚ), (184830371/500000000:ℚ), (93373567/200000000:ℚ)], ![(195999293/1000000000:ℚ), (334706083/1000000000:ℚ), (14665457/31250000:ℚ)], ![(79959969/500000000:ℚ), (370344211/1000000000:ℚ), (469735851/1000000000:ℚ)], ![(35908293/200000000:ℚ), (177374871/500000000:ℚ), (465708793/1000000000:ℚ)], ![(89814079/500000000:ℚ), (335091027/1000000000:ℚ), (97056163/200000000:ℚ)], ![(79918053/500000000:ℚ), (71006169/200000000:ℚ), (485133049/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 11,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 7 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)]]
      let A : Fin 7 → Fin 3 → ℚ := ![![(11498911/100000000:ℚ), (443548539/1000000000:ℚ), (441462351/1000000000:ℚ)], ![(95341261/1000000000:ℚ), (451590919/1000000000:ℚ), (22653391/50000000:ℚ)], ![(2978373/31250000:ℚ), (445628211/1000000000:ℚ), (459063853/1000000000:ℚ)], ![(87306257/1000000000:ℚ), (45046359/100000000:ℚ), (462230153/1000000000:ℚ)], ![(87529831/1000000000:ℚ), (447725433/1000000000:ℚ), (14523273/31250000:ℚ)], ![(3735461/62500000:ℚ), (23591987/50000000:ℚ), (117098221/250000000:ℚ)], ![(59844901/1000000000:ℚ), (117336649/250000000:ℚ), (470808503/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 7,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip110011Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip100101Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

