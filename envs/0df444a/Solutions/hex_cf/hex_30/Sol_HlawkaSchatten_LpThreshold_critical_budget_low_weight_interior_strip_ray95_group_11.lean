-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:23:25.514895+00:00
-- url     : https://prove2.me/submissions/540b0b02-046a-48c3-8078-2be997232eef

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

namespace HlawkaSeamLowStrip0111Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/25:ℚ), (137/400:ℚ), (51/400:ℚ), (9/100:ℚ)],![(42115201/200000000:ℚ), (15541599/40000000:ℚ), (20044201/50000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (137/400:ℚ), (3/16:ℚ), (3/100:ℚ)],![(107570951/500000000:ℚ), (355358041/1000000000:ℚ), (429500057/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (57/160:ℚ), (91/800:ℚ), (9/100:ℚ)],![(99593899/500000000:ℚ), (396348353/1000000000:ℚ), (404463849/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (333/800:ℚ), (91/800:ℚ), (3/100:ℚ)],![(141162521/1000000000:ℚ), (211557737/500000000:ℚ), (87144401/200000000:ℚ)]⟩,
  ⟨![(363/800:ℚ), (137/400:ℚ), (91/800:ℚ), (9/100:ℚ)],![(4017477/20000000:ℚ), (78583381/200000000:ℚ), (81241849/200000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (91/800:ℚ), (67/800:ℚ)],![(24244317/125000000:ℚ), (78919249/200000000:ℚ), (411449219/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (67/400:ℚ), (3/100:ℚ)],![(193905711/1000000000:ℚ), (178583409/500000000:ℚ), (448927471/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (317/800:ℚ), (91/800:ℚ), (3/100:ℚ)],![(70682311/500000000:ℚ), (407855367/1000000000:ℚ), (450780011/1000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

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

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (24116379/33554432:ℚ) (5924565151939,5924565151963) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (42992485/33554432:ℚ) (14811859182400,14811859182442) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (8120731/16777216:ℚ) (3166205175879,3166205175906) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (17045093/16777216:ℚ) (10254245635684,10254245635688) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (16509339/16777216:ℚ) (9748118016106,9748118016111) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (17608243/33554432:ℚ) (3598792604580,3598792604607) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32723405/33554432:ℚ) (9610313005985,9610313005990) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (34385459/33554432:ℚ) (10395374089788,10395374089794) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (9820735/33554432:ℚ) (1426443779549,1426443779570) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (23733697/33554432:ℚ) (5776253037987,5776253038011) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26597951/33554432:ℚ) (6919497765233,6919497765254) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(12477125/16777216:ℚ), (1027645/4194304:ℚ), (688509/8388608:ℚ)]

private def mixed_0000 : ℚ := (87409/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (1645805/8388608:ℚ) (756724438706,756724438723) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (6742803/8388608:ℚ) (7074035126123,7074035126143) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (10034413/8388608:ℚ) (13283525873950,13283525873979) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (403773/8388608:ℚ) (81607203468,81607203474) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (3790531/8388608:ℚ) (2839252576624,2839252576651) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4598077/8388608:ℚ) (3856067607179,3856067607206) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (8792381/8388608:ℚ) (10773567661771,10773567661780) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(3356045/4194304:ℚ), (3002345/8388608:ℚ), (53445/131072:ℚ)]

private def mixed_0001 : ℚ := (704845/1048576:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw17,pw28,pw29] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw30 := cornerPower qLo qHi (9182429/33554432:ℚ) (1282316672174,1282316672194) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (32760611/33554432:ℚ) (9627637293993,9627637293999) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (34348253/33554432:ℚ) (10377551952486,10377551952491) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw30,pw31,pw32,pw30]⟩

private def pw33 := cornerPower qLo qHi (3116293/16777216:ℚ) (693845954308,693845954323) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (9466619/16777216:ℚ) (4037357422240,4037357422267) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (15699205/16777216:ℚ) (9000904180167,9000904180177) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (11504901/16777216:ℚ) (5499516164266,5499516164291) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw38.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100 : Fin 3 → ℚ := ![(9971347/8388608:ℚ), (8909649/8388608:ℚ), (4077039/4194304:ℚ)]

private def mixed_00100 : ℚ := (867721/524288:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw18,pw18,pw28] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw39 := cornerPower qLo qHi (3406381/33554432:ℚ) (266322851496,266322851505) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (30148051/33554432:ℚ) (8439448408069,8439448408082) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (36960813/33554432:ℚ) (11656150580331,11656150580346) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower qLo qHi (428003/33554432:ℚ) (9944905383,9944905386) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (16349213/33554432:ℚ) (3199562819082,3199562819110) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (33982435/33554432:ℚ) (10202922545744,10202922545749) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (17205219/33554432:ℚ) (3469115224361,3469115224389) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw42,pw43,pw44,pw45]⟩

private def gap3Cap : ℚ := 4*(pw37.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_00101 : Fin 3 → ℚ := ![(14226841/16777216:ℚ), (2705115/4194304:ℚ), (-819407/2097152:ℚ)]

private def mixed_00101 : ℚ := (-28535/2097152:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw17,pw47,pw48] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw49 := cornerPower qLo qHi (6723547/33554432:ℚ) (782449175889,782449175905) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (18442277/33554432:ℚ) (3872685382898,3872685382926) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (23500763/33554432:ℚ) (5686658294374,5686658294399) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (31889371/33554432:ℚ) (9224993872882,9224993872890) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (3307741/33554432:ℚ) (254203529441,254203529451) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (13469475/33554432:ℚ) (2353542776352,2353542776378) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (28473565/33554432:ℚ) (7708669417328,7708669417345) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw53,pw54,pw55,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(13916649/16777216:ℚ), (720901/2097152:ℚ), (950841/4194304:ℚ)]

private def mixed_001100 : ℚ := (172343/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 0 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw15,pw57,pw58] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw59 := cornerPower qLo qHi (298149/33554432:ℚ) (5607124710,5607124713) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (8090459/33554432:ℚ) (1049172862432,1049172862451) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (25463973/33554432:ℚ) (6457789534404,6457789534426) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (33852581/33554432:ℚ) (10141197913882,10141197913886) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_001101 : Fin 3 → ℚ := ![(7879211/8388608:ℚ), (3283575/4194304:ℚ), (2877361/4194304:ℚ)]

private def mixed_001101 : ℚ := (2098863/1048576:ℚ)

private def form_001101 : CornerBilinear := cornerBilinearOf 0 shift_001101 mixed_001101

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101) (cross:=mixed_001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101) (ps:=profiles) box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw64,pw65,pw66] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw67 := cornerPower qLo qHi (4455317/33554432:ℚ) (407560325667,407560325679) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (16516203/33554432:ℚ) (3251514176133,3251514176160) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (33815445/33554432:ℚ) (10123571165689,10123571165693) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (21232533/33554432:ℚ) (4841631590284,4841631590311) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (446625/8388608:ℚ) (95754451732,95754451738) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (2699103/8388608:ℚ) (1657497248526,1657497248549) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (7786657/8388608:ℚ) (8886773808753,8886773808763) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (6738081/8388608:ℚ) (7066184889588,7066184889608) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw76.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0011100 : Fin 3 → ℚ := ![(7314843/8388608:ℚ), (1781515/4194304:ℚ), (831939/2097152:ℚ)]

private def mixed_0011100 : ℚ := (64007/131072:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw78,pw18,pw65] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw79 := cornerPower qLo qHi (8583/8388608:ℚ) (182339862,182339865) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2105735/8388608:ℚ) (1118327251059,1118327251079) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (8380025/8388608:ℚ) (9983787940110,9983787940113) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (6282873/8388608:ℚ) (6324658649041,6324658649063) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw79,pw80,pw81,pw82]⟩

private def gap5Cap : ℚ := 4*(pw75.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw75 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0011101 : Fin 3 → ℚ := ![(16280549/16777216:ℚ), (3731969/4194304:ℚ), (1241401/1048576:ℚ)]

private def mixed_0011101 : ℚ := (1103241/262144:ℚ)

private def form_0011101 : CornerBilinear := cornerBilinearOf 0 shift_0011101 mixed_0011101

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011101) (cross:=mixed_0011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011101) (ps:=profiles) box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt9 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw14,pw18,pw28] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw84 := cornerPower qLo qHi (247197/33554432:ℚ) (4166197577,4166197580) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (4441501/33554432:ℚ) (405558988049,405558988061) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (29112931/33554432:ℚ) (7984816406113,7984816406128) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (33307235/33554432:ℚ) (9883486957332,9883486957336) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw19,pw37,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(15984673/16777216:ℚ), (1568251/2097152:ℚ), (775903/1048576:ℚ)]

private def mixed_0011110 : ℚ := (975895/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 0 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt14 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw88,pw57,pw18] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw89 := cornerPower qLo qHi (307165/16777216:ℚ) (17634709250,17634709254) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (3887139/16777216:ℚ) (984932441998,984932442016) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (14987229/16777216:ℚ) (8362557778034,8362557778047) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw89,pw90,pw91,pw91]⟩

private def pw92 := cornerPower qLo qHi (101077/16777216:ℚ) (3028838939,3028838942) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (2198229/16777216:ℚ) (399059507585,399059507596) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (16676139/16777216:ℚ) (9904679820067,9904679820071) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (14578987/16777216:ℚ) (8004405833647,8004405833662) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw37,pw19,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(2050905/2097152:ℚ), (964665/1048576:ℚ), (285627/262144:ℚ)]

private def mixed_00111110 : ℚ := (251087/65536:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 0 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw97,pw17,pw98] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw99 := cornerPower qLo qHi (127295/33554432:ℚ) (1455134667,1455134670) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (6164161/33554432:ℚ) (681811409508,681811409523) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (31584575/33554432:ℚ) (9085636164171,9085636164180) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (29487423/33554432:ℚ) (8148222609977,8148222609992) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw37,pw75,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (307323/16777216:ℚ) (17649088558,17649088561) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1355899/16777216:ℚ) (185541159888,185541159896) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (15421317/16777216:ℚ) (8749693876813,8749693876824) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16469893/16777216:ℚ) (9711227957050,9711227957055) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw19,pw75,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw96.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(15795121/16777216:ℚ), (1474797/2097152:ℚ), (681127/1048576:ℚ)]

private def mixed_001111110 : ℚ := (59793/65536:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 0 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw38,pw58,pw17] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw109 := cornerPower qLo qHi (85811/33554432:ℚ) (778841749,778841752) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (4280115/33554432:ℚ) (382451903170,382451903181) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (31371469/33554432:ℚ) (8988666413495,8988666413505) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw109,pw110,pw111,pw111]⟩

private def pw112 := cornerPower qLo qHi (83059/4194304:ℚ) (19969897654,19969897657) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (345203/4194304:ℚ) (190973409631,190973409639) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (4111245/4194304:ℚ) (9687955825249,9687955825254) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (3849101/4194304:ℚ) (8727300936899,8727300936910) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw75,pw19,![pw112,pw113,pw114,pw115]⟩

private def gap7Cap : ℚ := 4*(pw107.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw107 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111110 : Fin 3 → ℚ := ![(7825213/8388608:ℚ), (293129/524288:ℚ), (220703/1048576:ℚ)]

private def mixed_0011111110 : ℚ := (-62303/16384:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt18 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw77,pw17,pw57] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw116 := cornerPower qLo qHi (163265/16777216:ℚ) (6476344744,6476344748) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1736129/16777216:ℚ) (274532246212,274532246222) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (16089663/16777216:ℚ) (9358291282463,9358291282470) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (15565375/16777216:ℚ) (8879594491980,8879594491990) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw75,pw107,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (128527/4194304:ℚ) (39893017727,39893017732) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (259599/4194304:ℚ) (121562505534,121562505540) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (3934705/4194304:ℚ) (9036929465275,9036929465284) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (4065777/4194304:ℚ) (9518688008932,9518688008938) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw19,pw107,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw108.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111110 : Fin 3 → ℚ := ![(7667715/8388608:ℚ), (174039/1048576:ℚ), (55359/262144:ℚ)]

private def mixed_00111111110 : ℚ := (-172851/32768:ℚ)

private def form_00111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111110 mixed_00111111110

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111110) (cross:=mixed_00111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111110) (ps:=profiles) box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw83,pw58,pw17] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw125 := cornerPower qLo qHi (159925/8388608:ℚ) (18802839023,18802839027) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (684213/8388608:ℚ) (188265425655,188265425663) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (7966539/8388608:ℚ) (9214352067244,9214352067252) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw107,pw107,![pw125,pw126,pw127,pw127]⟩

private def pw128 := cornerPower qLo qHi (263793/8388608:ℚ) (41563309968,41563309972) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (525937/8388608:ℚ) (124072794599,124072794605) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (8124815/8388608:ℚ) (9506187931736,9506187931742) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (7862671/8388608:ℚ) (9024666814382,9024666814392) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw107,pw19,![pw128,pw129,pw130,pw131]⟩

private def gap9Cap : ℚ := 4*(pw124.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111110 : Fin 3 → ℚ := ![(958209/1048576:ℚ), (33397/131072:ℚ), (15643/262144:ℚ)]

private def mixed_001111111110 : ℚ := (-38765/8192:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt22 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw76,pw17,pw58] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def pw132 := cornerPower qLo qHi (1516377/33554432:ℚ) (73844176222,73844176227) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (32038055/33554432:ℚ) (9293258358276,9293258358283) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw132,pw132,pw133,pw133]⟩

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_001111111111 : Fin 3 → ℚ := ![(15260839/16777216:ℚ), (63083/524288:ℚ), (36127/524288:ℚ)]

private def mixed_001111111111 : ℚ := (-72689/16384:ℚ)

private def form_001111111111 : CornerBilinear := cornerBilinearOf 0 shift_001111111111 mixed_001111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111) (cross:=mixed_001111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111) (ps:=profiles) box_001111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw134,pw58,pw17] (by decide +kernel) (gx:=gap9Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111 :=
  adaptiveCornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw135 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw135,pw135,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (12554709/33554432:ℚ) (2105285374788,2105285374813) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (4222507/33554432:ℚ) (374325339681,374325339692) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (54554155/33554432:ℚ) (21604818505491,21604818505606) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw137,pw138,pw138,pw139]⟩

private def gap10Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(3356045/4194304:ℚ), (-464731/2097152:ℚ), (53445/131072:ℚ)]

private def mixed_010 : ℚ := (-6325263/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw28,pw64,pw141] (by decide +kernel) (gx:=gap10Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw142 := cornerPower qLo qHi (2621905/33554432:ℚ) (175887836549,175887836557) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (14155311/33554432:ℚ) (2546289336286,2546289336312) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (47709743/33554432:ℚ) (17469195577863,17469195577932) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw142,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (8150517/33554432:ℚ) (1061543859099,1061543859118) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (238091/33554432:ℚ) (3925587207,3925587211) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (17015307/33554432:ℚ) (3408619677272,3408619677300) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (42181131/33554432:ℚ) (14371267549247,14371267549285) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw145,pw146,pw147,pw148]⟩

private def gap11Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw151 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(7879211/8388608:ℚ), (-4271727/8388608:ℚ), (2877361/4194304:ℚ)]

private def mixed_01100 : ℚ := (-4211669/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt12 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw149,pw150,pw151] (by decide +kernel) (gx:=gap11Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw152 := cornerPower qLo qHi (22233/262144:ℚ) (200284040178,200284040186) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (174375/262144:ℚ) (5240507572179,5240507572205) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (305447/262144:ℚ) (12741925993758,12741925993781) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw152,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (1274609/8388608:ℚ) (504666769138,504666769151) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (226033/8388608:ℚ) (32536643200,32536643204) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (6065423/8388608:ℚ) (5981245421419,5981245421443) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (9211151/8388608:ℚ) (11598117896377,11598117896391) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw155,pw156,pw157,pw158]⟩

private def gap12Cap : ℚ := 4*(pw37.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(15984673/16777216:ℚ), (-2364201/4194304:ℚ), (775903/1048576:ℚ)]

private def mixed_0110100 : ℚ := (-853633/262144:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 0 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt16 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw38,pw65,pw159] (by decide +kernel) (gx:=gap12Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def pw160 := cornerPower qLo qHi (2921137/33554432:ℚ) (208749757983,208749757991) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (26438991/33554432:ℚ) (6854068385562,6854068385582) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (34827599/33554432:ℚ) (10608027060946,10608027060953) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw160,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (601307/4194304:ℚ) (460238828691,460238828704) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (77019/4194304:ℚ) (17717677199,17717677203) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (3592997/4194304:ℚ) (7825024135959,7825024135975) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (4117285/4194304:ℚ) (9710524250600,9710524250605) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw37,pw19,![pw163,pw164,pw165,pw166]⟩

private def gap13Cap : ℚ := 4*(pw75.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw75 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010 : Fin 3 → ℚ := ![(15260839/16777216:ℚ), (-1196927/2097152:ℚ), (206993/524288:ℚ)]

private def mixed_01101010 : ℚ := (-620139/262144:ℚ)

private def form_01101010 : CornerBilinear := cornerBilinearOf 0 shift_01101010 mixed_01101010

private theorem check_01101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010) (cross:=mixed_01101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010) (ps:=profiles) box_01101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt27 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw83,pw58,pw66] (by decide +kernel) (gx:=gap13Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw167 := cornerPower qLo qHi (8129823/33554432:ℚ) (1057275180283,1057275180302) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (258785/33554432:ℚ) (4479959867,4479959870) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (25424609/33554432:ℚ) (6441974159590,6441974159612) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (33813217/33554432:ℚ) (10122513996635,10122513996638) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw167,pw168,pw169,pw170]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw76.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101011 : Fin 3 → ℚ := ![(15286127/16777216:ℚ), (-1222215/2097152:ℚ), (1349901/2097152:ℚ)]

private def mixed_01101011 : ℚ := (-285517/65536:ℚ)

private def form_01101011 : CornerBilinear := cornerBilinearOf 0 shift_01101011 mixed_01101011

private theorem check_01101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011) (cross:=mixed_01101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011) (ps:=profiles) box_01101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt33 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw134,pw65,pw47] (by decide +kernel) (gx:=gap14Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw171 := cornerPower qLo qHi (6595199/16777216:ℚ) (2276724069013,2276724069039) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (1793409/16777216:ℚ) (289026151351,289026151361) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (10182017/16777216:ℚ) (4531517893631,4531517893658) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (18570625/16777216:ℚ) (11746469237073,11746469237088) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw171,pw172,pw173,pw174]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw38.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw175 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_011011 : Fin 3 → ℚ := ![(214187/262144:ℚ), (-866271/4194304:ℚ), (-1333813/4194304:ℚ)]

private def mixed_011011 : ℚ := (122059/524288:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt36 pt31 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw76,pw150,pw175] (by decide +kernel) (gx:=gap15Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw176 := cornerPower qLo qHi (10937185/16777216:ℚ) (5075645039950,5075645039976) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (5840031/16777216:ℚ) (1877604717024,1877604717048) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (22617247/16777216:ℚ) (16054659159121,16054659159175) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw176,pw177,pw177,pw178]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw179 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw180 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw181 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(6135395/8388608:ℚ), (-73841/2097152:ℚ), (-3428717/8388608:ℚ)]

private def mixed_0111 : ℚ := (19513/65536:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt37 pt29 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw140,pw180,pw181] (by decide +kernel) (gx:=gap16Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw182 := cornerPower qLo qHi (9601/8388608:ℚ) (217787730,217787733) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (4203905/8388608:ℚ) (3345434991335,3345434991362) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (12573311/8388608:ℚ) (18992084112413,18992084112498) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw182,pw183,pw184,pw182]⟩

private def pw185 := cornerPower qLo qHi (4502431/33554432:ℚ) (414412390686,414412390698) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (45829217/33554432:ℚ) (16390496441027,16390496441085) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (12274785/33554432:ℚ) (2031373679477,2031373679502) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw185,pw185,pw186,pw187]⟩

private def pw188 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(14226841/16777216:ℚ), (2705115/4194304:ℚ), (1972525/8388608:ℚ)]

private def mixed_1000 : ℚ := (-1485649/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt39 pt9 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw98,pw188,pw27] (by decide +kernel) (gx:=gap0Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw189 := cornerPower qLo qHi (310723/8388608:ℚ) (53878689341,53878689346) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (2407875/8388608:ℚ) (1383125619982,1383125620003) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (10175037/8388608:ℚ) (13579785790621,13579785790652) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (3883581/8388608:ℚ) (2950511778981,2950511779009) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (3969617/33554432:ℚ) (339420231621,339420231631) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (37973423/33554432:ℚ) (12166335994693,12166335994712) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (21196207/33554432:ℚ) (4828509317025,4828509317051) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw193,pw193,pw194,pw195]⟩

private def pw196 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(16280549/16777216:ℚ), (3731969/4194304:ℚ), (-2005371/4194304:ℚ)]

private def mixed_100100 : ℚ := (-1132195/524288:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt41 pt15 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw14,pw29,pw196] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw197 := cornerPower qLo qHi (2167615/33554432:ℚ) (130095639816,130095639822) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (6361919/33554432:ℚ) (716804456773,716804456789) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (35581121/33554432:ℚ) (10974091448442,10974091448452) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (22998209/33554432:ℚ) (5495125174532,5495125174557) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (6275/65536:ℚ) (242736608101,242736608110) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (67453/65536:ℚ) (10467569501427,10467569501434) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (51069/65536:ℚ) (6734615070523,6734615070544) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw201,pw201,pw202,pw203]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(2050905/2097152:ℚ), (964665/1048576:ℚ), (-1790857/2097152:ℚ)]

private def mixed_10010100 : ℚ := (-877363/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt43 pt18 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw46,pw66,pw65] (by decide +kernel) (gx:=gap4Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw204 := cornerPower qLo qHi (2137353/33554432:ℚ) (127228711978,127228711985) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (4234505/33554432:ℚ) (376012542665,376012542676) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (33514231/33554432:ℚ) (9981017486377,9981017486380) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (27222775/33554432:ℚ) (7178896158383,7178896158402) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw37,pw75,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (1211295/16777216:ℚ) (155171836314,155171836321) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (16614497/16777216:ℚ) (9846714181791,9846714181795) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (14517345/16777216:ℚ) (7950831133948,7950831133963) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw208,pw208,pw209,pw210]⟩

private def gap17Cap : ℚ := 4*(pw107.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw107 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010100 : Fin 3 → ℚ := ![(7825213/8388608:ℚ), (293129/524288:ℚ), (-532461/1048576:ℚ)]

private def mixed_1001010100 : ℚ := (177081/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt45 pt22 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw83,pw17,pw57] (by decide +kernel) (gx:=gap6Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw211 := cornerPower qLo qHi (42185/1048576:ℚ) (61415356932,61415356937) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (74953/1048576:ℚ) (152732936433,152732936440) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (1039159/1048576:ℚ) (9858032818487,9858032818491) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (940855/1048576:ℚ) (8421401588917,8421401588930) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw75,pw107,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (1543773/33554432:ℚ) (75969858692,75969858697) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (33059235/33554432:ℚ) (9767102634857,9767102634862) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (30962083/33554432:ℚ) (8803463167623,8803463167634) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw107,pw107,![pw215,pw215,pw216,pw217]⟩

private def gap18Cap : ℚ := 4*(pw124.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010100 : Fin 3 → ℚ := ![(958209/1048576:ℚ), (33397/131072:ℚ), (116267/262144:ℚ)]

private def mixed_100101010100 : ℚ := (196847/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 0 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt47 pt26 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw134,pw17,pw57] (by decide +kernel) (gx:=gap8Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def pw218 := cornerPower qLo qHi (322647/8388608:ℚ) (57192339728,57192339733) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (453719/8388608:ℚ) (98176231456,98176231462) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (8197033/8388608:ℚ) (9640459348282,9640459348287) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (7803817/8388608:ℚ) (8917834356553,8917834356563) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw107,pw124,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (893725/16777216:ℚ) (95835168932,95835168938) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (631581/16777216:ℚ) (55278013733,55278013738) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (16145635/16777216:ℚ) (9409942536829,9409942536836) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (15883491/16777216:ℚ) (9168941568315,9168941568323) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw19,pw124,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap19Cap : ℚ := 4*(pw226.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw226 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010 : Fin 3 → ℚ := ![(15260839/16777216:ℚ), (63083/524288:ℚ), (-8929/262144:ℚ)]

private def mixed_1001010101010 : ℚ := (-35657/8192:ℚ)

private def form_1001010101010 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010 mixed_1001010101010

private theorem check_1001010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010) (cross:=mixed_1001010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010) (ps:=profiles) box_1001010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt49 pt27 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw134,pw17,pw58] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def pw227 := cornerPower qLo qHi (2076595/33554432:ℚ) (121544229590,121544229597) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1028019/33554432:ℚ) (39880904122,39880904127) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (32526413/33554432:ℚ) (9518779384383,9518779384390) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (31477837/33554432:ℚ) (9037019105872,9037019105881) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw19,pw107,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw231.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw231 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011 : Fin 3 → ℚ := ![(15278911/16777216:ℚ), (31693/262144:ℚ), (-27001/262144:ℚ)]

private def mixed_1001010101011 : ℚ := (-4495/1024:ℚ)

private def form_1001010101011 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011 mixed_1001010101011

private theorem check_1001010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011) (cross:=mixed_1001010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011) (ps:=profiles) box_1001010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt48 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw96,pw17,pw58] (by decide +kernel) (gx:=gap9Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw232 := cornerPower qLo qHi (617509/8388608:ℚ) (160016075120,160016075128) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (355365/8388608:ℚ) (66653401609,66653401614) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (8295387/8388608:ℚ) (9824439511147,9824439511152) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (7508955/8388608:ℚ) (8389707549184,8389707549197) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw107,pw75,![pw232,pw233,pw234,pw235]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw108.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010110 : Fin 3 → ℚ := ![(7909723/8388608:ℚ), (46007/131072:ℚ), (-15973/32768:ℚ)]

private def mixed_100101010110 : ℚ := (146407/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 0 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt46 pt48 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw17,pw57] (by decide +kernel) (gx:=gap8Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def pw236 := cornerPower qLo qHi (2711211/33554432:ℚ) (185477507818,185477507826) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (614059/33554432:ℚ) (17622381074,17622381078) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (32940373/33554432:ℚ) (9711502248791,9711502248796) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (30843221/33554432:ℚ) (8749957814197,8749957814208) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw19,pw75,![pw236,pw237,pw238,pw239]⟩

private def shift_100101010111 : Fin 3 → ℚ := ![(15335237/16777216:ℚ), (-300181/524288:ℚ), (-13791/65536:ℚ)]

private def mixed_100101010111 : ℚ := (291647/16384:ℚ)

private def form_100101010111 : CornerBilinear := cornerBilinearOf 0 shift_100101010111 mixed_100101010111

private theorem check_100101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111) (cross:=mixed_100101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111) (ps:=profiles) box_100101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw96,pw17,pw58] (by decide +kernel) (gx:=gap9Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw240 := cornerPower qLo qHi (3959331/33554432:ℚ) (338027314593,338027314604) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1862179/33554432:ℚ) (102262750370,102262750376) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (33789405/33554432:ℚ) (10111217928859,10111217928863) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (27497949/33554432:ℚ) (7294249974204,7294249974222) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw75,pw37,![pw240,pw241,pw242,pw243]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw96.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010110 : Fin 3 → ℚ := ![(502107/524288:ℚ), (1224633/1048576:ℚ), (-949459/1048576:ℚ)]

private def mixed_1001010110 : ℚ := (-230647/32768:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt46 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw83,pw18,pw65] (by decide +kernel) (gx:=gap6Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw244 := cornerPower qLo qHi (4674249/33554432:ℚ) (439756021654,439756021666) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (479945/33554432:ℚ) (11924606973,11924606976) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (33074487/33554432:ℚ) (9774245580327,9774245580332) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (28880183/33554432:ℚ) (7883875748607,7883875748623) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw19,pw37,![pw244,pw245,pw246,pw247]⟩

private def shift_1001010111 : Fin 3 → ℚ := ![(16029043/16777216:ℚ), (296563/262144:ℚ), (-457231/524288:ℚ)]

private def mixed_1001010111 : ℚ := (-426297/65536:ℚ)

private def form_1001010111 : CornerBilinear := cornerBilinearOf 0 shift_1001010111 mixed_1001010111

private theorem check_1001010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111) (cross:=mixed_1001010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111) (ps:=profiles) box_1001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw134,pw18,pw57] (by decide +kernel) (gx:=gap7Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw248 := cornerPower qLo qHi (1479511/8388608:ℚ) (639171071718,639171071733) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (430935/8388608:ℚ) (90477899149,90477899154) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (9006249/8388608:ℚ) (11191866257672,11191866257683) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (5860521/8388608:ℚ) (5664169846784,5664169846808) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(16127717/16777216:ℚ), (1955209/2097152:ℚ), (-755667/1048576:ℚ)]

private def mixed_10010110 : ℚ := (-451621/131072:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt42 pt44 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw63,pw252,pw150] (by decide +kernel) (gx:=gap4Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw253 := cornerPower qLo qHi (1038361/4194304:ℚ) (1094004102861,1094004102880) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (10215/4194304:ℚ) (720816749,720816753) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (4204519/4194304:ℚ) (10038628389449,10038628389452) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (3155943/4194304:ℚ) (6371011477046,6371011477069) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_10010111 : Fin 3 → ℚ := ![(7867803/8388608:ℚ), (781549/1048576:ℚ), (-1535487/2097152:ℚ)]

private def mixed_10010111 : ℚ := (-927395/262144:ℚ)

private def form_10010111 : CornerBilinear := cornerBilinearOf 0 shift_10010111 mixed_10010111

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111) (cross:=mixed_10010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111) (ps:=profiles) box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw76,pw257,pw65] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw258 := cornerPower qLo qHi (2223431/8388608:ℚ) (1219005396301,1219005396321) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (126279/8388608:ℚ) (12930927974,12930927977) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (10359481/8388608:ℚ) (13972007127447,13972007127481) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (4068025/8388608:ℚ) (3175676982570,3175676982597) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(16669549/16777216:ℚ), (3132147/4194304:ℚ), (-2394371/4194304:ℚ)]

private def mixed_100110 : ℚ := (-208071/131072:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 0 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt40 pt42 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw56,pw262,pw179] (by decide +kernel) (gx:=gap2Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw263 := cornerPower qLo qHi (7516273/16777216:ℚ) (2800890152761,2800890152788) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (872335/16777216:ℚ) (92225313926,92225313932) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (17649551/16777216:ℚ) (10836548846886,10836548846894) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (9260943/16777216:ℚ) (3899214724879,3899214724906) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_100111 : Fin 3 → ℚ := ![(7597993/8388608:ℚ), (207323/524288:ℚ), (-1265677/2097152:ℚ)]

private def mixed_100111 : ℚ := (-1801551/1048576:ℚ)

private def form_100111 : CornerBilinear := cornerBilinearOf 0 shift_100111 mixed_100111

private theorem check_100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111) (cross:=mixed_100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111) (ps:=profiles) box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw76,pw267,pw150] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw268 := cornerPower qLo qHi (5059233/33554432:ℚ) (498530178139,498530178152) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (62049631/33554432:ℚ) (26495251536635,26495251536811) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw268,pw268,pw269,pw268]⟩

private def pw270 := cornerPower qLo qHi (12741007/16777216:ℚ) (6465042695046,6465042695068) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (4036209/16777216:ℚ) (1045467164155,1045467164174) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (20813425/16777216:ℚ) (14073106837520,14073106837555) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw270,pw271,pw272,pw271]⟩

private def gap23Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw273 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(6097069/8388608:ℚ), (7211713/16777216:ℚ), (-515215/2097152:ℚ)]

private def mixed_101 : ℚ := (-5428639/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt60 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw27,pw273,pw64] (by decide +kernel) (gx:=gap23Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def pw274 := cornerPower qLo qHi (2931789/33554432:ℚ) (209957535433,209957535441) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (834637/33554432:ℚ) (28662913231,28662913235) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (30622643/33554432:ℚ) (8650984719692,8650984719704) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (32719795/33554432:ℚ) (9608632688969,9608632688974) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw75,pw19,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (3336671/33554432:ℚ) (257736383619,257736383628) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (190943/33554432:ℚ) (2766960965,2766960968) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (31266337/33554432:ℚ) (8940969723654,8940969723663) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (32314913/33554432:ℚ) (9420864894733,9420864894740) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw75,pw107,![pw278,pw279,pw280,pw281]⟩

private def shift_11000000000 : Fin 3 → ℚ := ![(15260839/16777216:ℚ), (-91709/262144:ℚ), (-17965/262144:ℚ)]

private def mixed_11000000000 : ℚ := (19417/4096:ℚ)

private def form_11000000000 : CornerBilinear := cornerBilinearOf 0 shift_11000000000 mixed_11000000000

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000) (cross:=mixed_11000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000) (ps:=profiles) box_11000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt51 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw96,pw17,pw17] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw282 := cornerPower qLo qHi (4198411/33554432:ℚ) (370945339289,370945339300) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (4107/33554432:ℚ) (6298972,6298975) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (31453173/33554432:ℚ) (9025798836787,9025798836796) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw282,pw283,pw284,pw284]⟩

private def shift_11000000001 : Fin 3 → ℚ := ![(15335237/16777216:ℚ), (1953/131072:ℚ), (-13791/65536:ℚ)]

private def mixed_11000000001 : ℚ := (-56781/8192:ℚ)

private def form_11000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000001 mixed_11000000001

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001) (cross:=mixed_11000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001) (ps:=profiles) box_11000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw108,pw17,pw58] (by decide +kernel) (gx:=gap17Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw285 := cornerPower qLo qHi (5868433/33554432:ℚ) (630699411864,630699411879) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (423023/33554432:ℚ) (9762129331,9762129335) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (29783151/33554432:ℚ) (8278122202931,8278122202944) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (31880303/33554432:ℚ) (9220836542748,9220836542756) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw37,pw75,![pw285,pw286,pw287,pw288]⟩

private def shift_1100000001 : Fin 3 → ℚ := ![(7862047/8388608:ℚ), (-830091/1048576:ℚ), (-426691/1048576:ℚ)]

private def mixed_1100000001 : ℚ := (208645/65536:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt35 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw108,pw57,pw17] (by decide +kernel) (gx:=gap22Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw289 := cornerPower qLo qHi (1479769/8388608:ℚ) (639347740478,639347740493) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (93095/8388608:ℚ) (7975778509,7975778512) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (7957415/8388608:ℚ) (9197631390228,9197631390236) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (7433127/8388608:ℚ) (8255823299197,8255823299210) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw75,pw37,![pw289,pw290,pw291,pw292]⟩

private def shift_1100000010 : Fin 3 → ℚ := ![(16029043/16777216:ℚ), (-680997/1048576:ℚ), (-457231/524288:ℚ)]

private def mixed_1100000010 : ℚ := (242373/65536:ℚ)

private def form_1100000010 : CornerBilinear := cornerBilinearOf 0 shift_1100000010 mixed_1100000010

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010) (cross:=mixed_1100000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010) (ps:=profiles) box_1100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw108,pw17,pw57] (by decide +kernel) (gx:=gap17Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw293 := cornerPower qLo qHi (1828601/8388608:ℚ) (894200394023,894200394040) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (268551/8388608:ℚ) (42757764747,42757764751) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (7608583/8388608:ℚ) (8566819033494,8566819033505) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw293,pw294,pw295,pw295]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(8122093/8388608:ℚ), (-224035/262144:ℚ), (-946783/1048576:ℚ)]

private def mixed_1100000011 : ℚ := (137347/32768:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt66 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw96,pw58,pw58] (by decide +kernel) (gx:=gap22Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw296 := cornerPower qLo qHi (2449397/8388608:ℚ) (1421118716156,1421118716178) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (696331/8388608:ℚ) (193577542492,193577542500) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (6987787/8388608:ℚ) (7485707310601,7485707310618) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (8036363/8388608:ℚ) (9342682416997,9342682417004) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw296,pw297,pw298,pw299]⟩

private def shift_11000001 : Fin 3 → ℚ := ![(15286127/16777216:ℚ), (-1222215/2097152:ℚ), (-1242979/2097152:ℚ)]

private def mixed_11000001 : ℚ := (836183/262144:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt67 pt36 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw134,pw57,pw18] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw300 := cornerPower qLo qHi (9053337/33554432:ℚ) (1253861377984,1253861378004) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1432423/33554432:ℚ) (67470009555,67470009560) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (32889703/33554432:ℚ) (9687835842191,9687835842196) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (26598247/33554432:ℚ) (6919619815437,6919619815457) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw75,pw13,![pw300,pw301,pw302,pw303]⟩

private def shift_110000100 : Fin 3 → ℚ := ![(7867803/8388608:ℚ), (-694629/1048576:ℚ), (-1535487/2097152:ℚ)]

private def mixed_110000100 : ℚ := (249189/65536:ℚ)

private def form_110000100 : CornerBilinear := cornerBilinearOf 0 shift_110000100 mixed_110000100

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100) (cross:=mixed_110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100) (ps:=profiles) box_110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt66 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw96,pw18,pw98] (by decide +kernel) (gx:=gap17Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw304 := cornerPower qLo qHi (4988933/16777216:ℚ) (1462786271084,1462786271106) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (1302523/16777216:ℚ) (174098667430,174098667438) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (15982587/16777216:ℚ) (9259773686950,9259773686958) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (13885435/16777216:ℚ) (7409328280237,7409328280255) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw304,pw305,pw306,pw307]⟩

private def shift_110000101 : Fin 3 → ℚ := ![(495579/524288:ℚ), (-817551/1048576:ℚ), (-376977/524288:ℚ)]

private def mixed_110000101 : ℚ := (470799/131072:ℚ)

private def form_110000101 : CornerBilinear := cornerBilinearOf 0 shift_110000101 mixed_110000101

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000101) (cross:=mixed_110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000101) (ps:=profiles) box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt69 pt67 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw134,pw17,pw57] (by decide +kernel) (gx:=gap22Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw308 := cornerPower qLo qHi (6148863/16777216:ℚ) (2037394345508,2037394345533) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (2239745/16777216:ℚ) (411070679992,411070680003) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (14822657/16777216:ℚ) (8217482459800,8217482459814) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw308,pw309,pw310,pw310]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(7386391/8388608:ℚ), (-137339/524288:ℚ), (-364817/1048576:ℚ)]

private def mixed_11000011 : ℚ := (40831/65536:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt70 pt68 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw83,pw58,pw58] (by decide +kernel) (gx:=gap14Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw311 := cornerPower qLo qHi (17787369/33554432:ℚ) (3656990445930,3656990445958) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (7378455/33554432:ℚ) (906642972130,906642972147) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (24155671/33554432:ℚ) (5939871597972,5939871597996) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (32544279/33554432:ℚ) (9527067602474,9527067602480) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw311,pw312,pw313,pw314]⟩

private def shift_110001 : Fin 3 → ℚ := ![(214187/262144:ℚ), (-866271/4194304:ℚ), (455469/4194304:ℚ)]

private def mixed_110001 : ℚ := (-107267/262144:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 0 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt71 pt37 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw38,pw98,pw47] (by decide +kernel) (gx:=gap15Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw315 := cornerPower qLo qHi (16247263/33554432:ℚ) (3167997766648,3167997766675) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (4724257/33554432:ℚ) (447236222856,447236222868) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (34084385/33554432:ℚ) (10251480129801,10251480129805) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (21501473/33554432:ℚ) (4939190621808,4939190621835) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw37,pw3,![pw315,pw316,pw317,pw318]⟩

private def pw319 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_1100100 : Fin 3 → ℚ := ![(7597993/8388608:ℚ), (-30087/2097152:ℚ), (-1265677/2097152:ℚ)]

private def mixed_1100100 : ℚ := (456261/524288:ℚ)

private def form_1100100 : CornerBilinear := cornerBilinearOf 0 shift_1100100 mixed_1100100

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100) (cross:=mixed_1100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100) (ps:=profiles) box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt70 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw83,pw66,pw319] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw320 := cornerPower qLo qHi (17817257/33554432:ℚ) (3666734536031,3666734536059) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (7348567/33554432:ℚ) (900829018216,900829018234) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (32514391/33554432:ℚ) (9513203755607,9513203755613) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (24125783/33554432:ℚ) (5928227212461,5928227212485) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw320,pw321,pw322,pw323]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(16138473/16777216:ℚ), (-486287/1048576:ℚ), (-2824959/4194304:ℚ)]

private def mixed_1100101 : ℚ := (374933/262144:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 0 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt73 pt71 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw38,pw18,pw98] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw324 := cornerPower qLo qHi (21268587/33554432:ℚ) (4854668599304,4854668599330) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (12285845/33554432:ℚ) (2034275459378,2034275459403) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (29063061/33554432:ℚ) (7963148364098,7963148364114) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw324,pw325,pw326,pw326]⟩

private def shift_110011 : Fin 3 → ℚ := ![(17526977/16777216:ℚ), (-833413/1048576:ℚ), (-840885/1048576:ℚ)]

private def mixed_110011 : ℚ := (2038313/1048576:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 0 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt74 pt72 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw140,pw17,pw17] (by decide +kernel) (gx:=gap15Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw327 := cornerPower qLo qHi (25681929/33554432:ℚ) (6545616957833,6545616957854) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (16261111/33554432:ℚ) (3172278507542,3172278507570) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (41426935/33554432:ℚ) (13966134880837,13966134880871) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw327,pw328,pw328,pw329]⟩

private def shift_11010 : Fin 3 → ℚ := ![(6135395/8388608:ℚ), (-73841/2097152:ℚ), (-1192079/4194304:ℚ)]

private def mixed_11010 : ℚ := (197353/524288:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt72 pt38 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw14,pw196,pw262] (by decide +kernel) (gx:=gap16Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw330 := cornerPower qLo qHi (14957807/16777216:ℚ) (8336552621774,8336552621787) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (10208017/16777216:ℚ) (4549871708274,4549871708301) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (18596625/16777216:ℚ) (11772545835192,11772545835208) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw330,pw331,pw331,pw332]⟩

private def shift_11011 : Fin 3 → ℚ := ![(4806579/8388608:ℚ), (1246515/8388608:ℚ), (1465553/4194304:ℚ)]

private def mixed_11011 : ℚ := (-752467/2097152:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw180,pw65,pw267] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw333 := cornerPower qLo qHi (27549339/33554432:ℚ) (7315867959268,7315867959287) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (10199397/33554432:ℚ) (1514594559649,1514594559671) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (39559525/33554432:ℚ) (12981553987043,12981553987069) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw333,pw334,pw335,pw334]⟩

private def shift_111000 : Fin 3 → ℚ := ![(6097069/8388608:ℚ), (1735043/2097152:ℚ), (-515215/2097152:ℚ)]

private def mixed_111000 : ℚ := (-6661/8192:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 0 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt73 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw319,pw56,pw267,pw179] (by decide +kernel) (gx:=gap13Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw336 := cornerPower qLo qHi (29541315/33554432:ℚ) (8171838340703,8171838340717) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (12401725/33554432:ℚ) (2064770350190,2064770350215) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (37567549/33554432:ℚ) (11960875435730,11960875435748) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw336,pw337,pw338,pw337]⟩

private def shift_111001 : Fin 3 → ℚ := ![(12980041/16777216:ℚ), (237285/524288:ℚ), (-1245743/4194304:ℚ)]

private def mixed_111001 : ℚ := (-210991/524288:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt78 pt74 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw140,pw159,pw196] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def pw339 := cornerPower qLo qHi (32916211/33554432:ℚ) (9700214259668,9700214259673) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (17415437/33554432:ℚ) (3536536046348,3536536046376) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (34192653/33554432:ℚ) (10303140003276,10303140003282) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw339,pw340,pw341,pw340]⟩

private def shift_11101 : Fin 3 → ℚ := ![(14211781/16777216:ℚ), (166635/1048576:ℚ), (-852971/2097152:ℚ)]

private def mixed_11101 : ℚ := (38217/1048576:ℚ)

private def form_11101 : CornerBilinear := cornerBilinearOf 0 shift_11101 mixed_11101

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101) (cross:=mixed_11101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101) (ps:=profiles) box_11101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt79 pt75 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw27,pw47,pw65] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw342 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (6685223/8388608:ℚ) (6978529262191,6978529262211) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (3800537/8388608:ℚ) (2851140842830,2851140842857) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (7994841/8388608:ℚ) (9266289686830,9266289686838) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (5897689/8388608:ℚ) (5721211534583,5721211534607) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw3,pw342,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (17030027/16777216:ℚ) (10239883831755,10239883831759) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (12330101/16777216:ℚ) (6137706197404,6137706197427) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (16524405/16777216:ℚ) (9762221419741,9762221419746) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw342,![pw347,pw348,pw348,pw349]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11110 : Fin 3 → ℚ := ![(4438999/4194304:ℚ), (-2914149/8388608:ℚ), (-1302933/2097152:ℚ)]

private def mixed_11110 : ℚ := (1327865/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 0 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt81 pt77 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw196,pw58,pw47] (by decide +kernel) (gx:=gap16Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw350 := cornerPower qLo qHi (14897891/16777216:ℚ) (8283687287653,8283687287666) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (10267933/16777216:ℚ) (4592271516255,4592271516282) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (14462237/16777216:ℚ) (7903047819522,7903047819537) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw342,pw342,![pw350,pw351,pw352,pw352]⟩

private def pw353 := cornerPower qLo qHi (17386811/16777216:ℚ) (10581981011137,10581981011144) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (11973317/16777216:ℚ) (5858607603638,5858607603662) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (16167621/16777216:ℚ) (9430260022414,9430260022421) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw342,pw0,![pw353,pw354,pw355,pw354]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw196.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110 : Fin 3 → ℚ := ![(21856935/16777216:ℚ), (-2453023/4194304:ℚ), (-4375973/4194304:ℚ)]

private def mixed_111110 : ℚ := (1197479/1048576:ℚ)

private def form_111110 : CornerBilinear := cornerBilinearOf 0 shift_111110 mixed_111110

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110) (cross:=mixed_111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110) (ps:=profiles) box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt80 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw15,pw18,pw65] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_111111 : RayRectangle := box_11111.half false true

private def pw356 := cornerPower qLo qHi (38124615/33554432:ℚ) (12243201774101,12243201774121) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (28984249/33554432:ℚ) (7928949626712,7928949626727) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw356,pw357,pw357,pw357]⟩

private def shift_111111 : Fin 3 → ℚ := ![(22927281/16777216:ℚ), (-2809805/4194304:ℚ), (-3523373/4194304:ℚ)]

private def mixed_111111 : ℚ := (913279/1048576:ℚ)

private def form_111111 : CornerBilinear := cornerBilinearOf 0 shift_111111 mixed_111111

private theorem check_111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111) (cross:=mixed_111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111) (ps:=profiles) box_111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt82 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw252,pw65,pw58,pw17] (by decide +kernel) (gx:=gap25Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (137/400:ℚ), (51/400:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (137/400:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (57/160:ℚ), (91/800:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (333/800:ℚ), (91/800:ℚ), (3/100:ℚ)], ![(363/800:ℚ), (137/400:ℚ), (91/800:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (91/800:ℚ), (67/800:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (67/400:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (317/800:ℚ), (91/800:ℚ), (3/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(42115201/200000000:ℚ), (15541599/40000000:ℚ), (20044201/50000000:ℚ)], ![(107570951/500000000:ℚ), (355358041/1000000000:ℚ), (429500057/1000000000:ℚ)], ![(99593899/500000000:ℚ), (396348353/1000000000:ℚ), (404463849/1000000000:ℚ)], ![(141162521/1000000000:ℚ), (211557737/500000000:ℚ), (87144401/200000000:ℚ)], ![(4017477/20000000:ℚ), (78583381/200000000:ℚ), (81241849/200000000:ℚ)], ![(24244317/125000000:ℚ), (78919249/200000000:ℚ), (411449219/1000000000:ℚ)], ![(193905711/1000000000:ℚ), (178583409/500000000:ℚ), (448927471/1000000000:ℚ)], ![(70682311/500000000:ℚ), (407855367/1000000000:ℚ), (450780011/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamLowStrip0111Chart0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamLowStrip1111Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(19/40:ℚ), (321/800:ℚ), (99/1600:ℚ), (99/1600:ℚ)],![(30890087/250000000:ℚ), (43793991/100000000:ℚ), (219249871/500000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (321/800:ℚ), (3/32:ℚ), (3/100:ℚ)],![(30890087/250000000:ℚ), (419243151/1000000000:ℚ), (457196501/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (93/200:ℚ), (3/100:ℚ), (3/100:ℚ)],![(59763983/1000000000:ℚ), (94690907/200000000:ℚ), (233390741/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (87/1600:ℚ), (87/1600:ℚ)],![(10827691/100000000:ℚ), (88962853/200000000:ℚ), (17876353/40000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (63/800:ℚ), (3/100:ℚ)],![(4329741/40000000:ℚ), (84850791/200000000:ℚ), (11687563/25000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)],![(59763919/1000000000:ℚ), (473309511/1000000000:ℚ), (46692657/100000000:ℚ)]⟩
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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (637001/33554432:ℚ) (18677255582,18677255586) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (66471863/33554432:ℚ) (29549918155893,29549918156112) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1730597/4194304:ℚ) (2458323561218,2458323561244) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2463707/4194304:ℚ) (4302901180111,4302901180138) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5924901/4194304:ℚ) (17289322125717,17289322125784) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1360023/33554432:ℚ) (62145464640,62145464645) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (65748841/33554432:ℚ) (29042106113775,29042106113987) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (5189049/8388608:ℚ) (4670608320947,4670608320974) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3199559/8388608:ℚ) (2170376359009,2170376359035) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (11588167/8388608:ℚ) (16688204663841,16688204663902) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(6660753/8388608:ℚ), (-161759/16777216:ℚ), (-261635/8388608:ℚ)]

private def mixed_0 : ℚ := (-1228599/8388608:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (8908537/16777216:ℚ) (3666674845231,3666674845258) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (12062983/16777216:ℚ) (5928298483726,5928298483750) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (21491449/16777216:ℚ) (14806624499026,14806624499068) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw18,pw20]⟩

private def pw21 := cornerPower qLo qHi (7334677/16777216:ℚ) (2694395313572,2694395313599) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (9442539/16777216:ℚ) (4021092408485,4021092408512) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (4603003/8388608:ℚ) (3862617253357,3862617253385) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (5882757/8388608:ℚ) (5698270062742,5698270062766) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (3785605/8388608:ℚ) (2833406665068,2833406665095) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (2505851/8388608:ℚ) (1473381616551,1473381616573) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(7976319/8388608:ℚ), (225823/2097152:ℚ), (1053931/8388608:ℚ)]

private def mixed_1000 : ℚ := (28705/524288:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 2 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw14,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def pw31 := cornerPower qLo qHi (21696781/33554432:ℚ) (5010488636480,5010488636506) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (28634867/33554432:ℚ) (7777998386684,7777998386700) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (38473997/33554432:ℚ) (12421509474653,12421509474675) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw31,pw32,pw31,pw33]⟩

private def pw34 := cornerPower qLo qHi (22443531/33554432:ℚ) (5286551887636,5286551887662) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (27888117/33554432:ℚ) (7458969874771,7458969874789) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (11110901/33554432:ℚ) (1734670636566,1734670636589) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5666315/33554432:ℚ) (596618917544,596618917558) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw38.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_1001 : Fin 3 → ℚ := ![(8167045/8388608:ℚ), (162785/4194304:ℚ), (2396723/16777216:ℚ)]

private def mixed_1001 : ℚ := (-37953/1048576:ℚ)

private def form_1001 : CornerBilinear := cornerBilinearOf 2 shift_1001 mixed_1001

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001) (cross:=mixed_1001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001) (ps:=profiles) box_1001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw40,pw41,pw42] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw43 := cornerPower qLo qHi (24824557/33554432:ℚ) (6202667744304,6202667744327) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (17118483/33554432:ℚ) (3441437165750,3441437165777) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (42284307/33554432:ℚ) (14427022703006,14427022703045) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw43,pw44,pw45,pw44]⟩

private def gap4Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(5345187/8388608:ℚ), (225823/2097152:ℚ), (1053931/8388608:ℚ)]

private def mixed_1010 : ℚ := (-325703/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw46,pw47,pw48] (by decide +kernel) (gx:=gap4Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw49 := cornerPower qLo qHi (2849545/4194304:ℚ) (5418880146895,5418880146920) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (2393335/4194304:ℚ) (4109734090312,4109734090340) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (3441911/4194304:ℚ) (7309954847260,7309954847278) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (296183/4194304:ℚ) (149813178760,149813178767) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (26675025/33554432:ℚ) (6951304644375,6951304644395) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (23656623/33554432:ℚ) (5746550413552,5746550413577) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (6879407/33554432:ℚ) (811391717238,811391717255) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw53,pw54,pw54,pw55]⟩

private def gap5Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(1925703/4194304:ℚ), (162785/4194304:ℚ), (2396723/16777216:ℚ)]

private def mixed_10110 : ℚ := (76427/1048576:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw57,pw58] (by decide +kernel) (gx:=gap5Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw59 := cornerPower qLo qHi (7194795/8388608:ℚ) (7840219299005,7840219299020) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (5388117/8388608:ℚ) (4957770173006,4957770173033) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (9582421/8388608:ℚ) (12347743760421,12347743760442) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw59,pw60,pw61,pw60]⟩

private def pw62 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw62.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10111 : Fin 3 → ℚ := ![(6436369/8388608:ℚ), (391597/4194304:ℚ), (-11765/1048576:ℚ)]

private def mixed_10111 : ℚ := (-37979/1048576:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw46,pw42,pw41] (by decide +kernel) (gx:=gap6Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw63 := cornerPower qLo qHi (29551687/33554432:ℚ) (8176386294418,8176386294432) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (37557177/33554432:ℚ) (11955641883856,11955641883874) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw63,pw64,pw63,pw63]⟩

private def pw65 := cornerPower qLo qHi (22818169/33554432:ℚ) (5427099171320,5427099171346) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (27513479/33554432:ℚ) (7300780415274,7300780415293) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (6040953/33554432:ℚ) (660338310930,660338310946) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw65,pw66,pw67,pw65]⟩

private def pw68 := cornerPower qLo qHi (30753109/33554432:ℚ) (8709474465184,8709474465195) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (36355755/33554432:ℚ) (11355168610575,11355168610588) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (13975893/33554432:ℚ) (2495326042498,2495326042525) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw68,pw69,pw70,pw70]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw62.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(3673627/4194304:ℚ), (186817/4194304:ℚ), (852633/16777216:ℚ)]

private def mixed_1100 : ℚ := (-40017/2097152:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 2 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw72,pw73,pw74] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw75 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (26758911/33554432:ℚ) (6985983843689,6985983843709) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (31961345/33554432:ℚ) (9258015712976,9258015712984) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (9981695/33554432:ℚ) (1463676079084,1463676079106) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (18370303/33554432:ℚ) (3848757954397,3848757954425) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw75,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (449919/524288:ℚ) (7846971781242,7846971781257) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (467585/524288:ℚ) (8340892984688,8340892984701) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (74369/524288:ℚ) (452553277384,452553277396) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (56703/524288:ℚ) (294430957902,294430957912) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw75,![pw80,pw81,pw82,pw83]⟩

private def gap8Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw62.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(3396083/2097152:ℚ), (-2156981/4194304:ℚ), (7036255/16777216:ℚ)]

private def mixed_11010 : ℚ := (-2410543/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 2 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt8 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw84,pw85,pw39] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw86 := cornerPower qLo qHi (6891281/8388608:ℚ) (7322512898626,7322512898644) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (7788783/8388608:ℚ) (8890619815237,8890619815247) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (599825/8388608:ℚ) (152814090692,152814090700) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (2696977/8388608:ℚ) (1655428462684,1655428462707) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw17,pw75,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (15778593/16777216:ℚ) (9073151832599,9073151832608) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (17775839/16777216:ℚ) (10959701976264,10959701976273) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (3195681/16777216:ℚ) (722069484983,722069484999) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw90,pw91,pw92,pw92]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw38.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_110110 : Fin 3 → ℚ := ![(3381683/4194304:ℚ), (102189/2097152:ℚ), (375657/16777216:ℚ)]

private def mixed_110110 : ℚ := (267/131072:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 2 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt15 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw93,pw94,pw28] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half true false

private def pw95 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (29542565/33554432:ℚ) (8172386395928,8172386395942) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (33371995/33554432:ℚ) (9913961997096,9913961997099) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4376741/33554432:ℚ) (396226653748,396226653760) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (8571045/33554432:ℚ) (1149654072324,1149654072344) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw95,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (30979533/33554432:ℚ) (8811328360579,8811328360590) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (31935027/33554432:ℚ) (9245935902480,9245935902488) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (2574899/33554432:ℚ) (170916168255,170916168263) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1619405/33554432:ℚ) (81952878991,81952878997) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw95,![pw100,pw101,pw102,pw103]⟩

private def gap12Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw29.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_1101110 : Fin 3 → ℚ := ![(1052067/1048576:ℚ), (-87565/2097152:ℚ), (545351/8388608:ℚ)]

private def mixed_1101110 : ℚ := (-51819/131072:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 2 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw105,pw106,pw85] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half true true

private def box_11011110 : RayRectangle := box_1101111.half false false

private def pw107 := cornerPower qLo qHi (7527751/8388608:ℚ) (8423017153917,8423017153929) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (8200889/8388608:ℚ) (9647648154987,9647648154992) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (187719/8388608:ℚ) (24239515584,24239515588) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1236295/8388608:ℚ) (480835185570,480835185583) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw27,pw95,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (4012389/4194304:ℚ) (9321344899884,9321344899892) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (4376219/4194304:ℚ) (10696097419392,10696097419399) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (342373/4194304:ℚ) (188497926416,188497926424) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw111,pw112,pw113,pw113]⟩

private def pw114 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw114.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw40.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_11011110 : Fin 3 → ℚ := ![(671561/1048576:ℚ), (135557/2097152:ℚ), (-85531/8388608:ℚ)]

private def mixed_11011110 : ℚ := (26513/262144:ℚ)

private def form_11011110 : CornerBilinear := cornerBilinearOf 2 shift_11011110 mixed_11011110

private theorem check_11011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011110) (cross:=mixed_11011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011110) (ps:=profiles) box_11011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt19 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw115,pw116,pw117] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11011111 : RayRectangle := box_1101111.half false true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw118 := cornerPower qLo qHi (30626089/33554432:ℚ) (8652527739253,8652527739265) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32288471/33554432:ℚ) (9408649792252,9408649792259) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (831191/33554432:ℚ) (28475572634,28475572639) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (3363113/33554432:ℚ) (260981124257,260981124266) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw104,pw95,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (32471529/33554432:ℚ) (9493334797797,9493334797804) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (34637335/33554432:ℚ) (10516322341411,10516322341417) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1014249/33554432:ℚ) (39037552218,39037552223) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw104,pw0,![pw122,pw123,pw124,pw124]⟩

private def pw125 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw126.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_110111110 : Fin 3 → ℚ := ![(-465185/1048576:ℚ), (98595/524288:ℚ), (-1222277/8388608:ℚ)]

private def mixed_110111110 : ℚ := (35667/32768:ℚ)

private def form_110111110 : CornerBilinear := cornerBilinearOf 2 shift_110111110 mixed_110111110

private theorem check_110111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111110) (cross:=mixed_110111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111110) (ps:=profiles) box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw115,pw127,pw106] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def box_1101111110 : RayRectangle := box_110111111.half true false

private def pw128 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (31510879/33554432:ℚ) (9052058797505,9052058797514) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (33500833/33554432:ℚ) (9974694041503,9974694041506) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (53599/33554432:ℚ) (369406591,369406594) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (2150751/33554432:ℚ) (128495087967,128495087974) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw104,pw128,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (16020387/16777216:ℚ) (9294508447027,9294508447035) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (16485469/16777216:ℚ) (9725788527755,9725788527760) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (756829/16777216:ℚ) (73634422642,73634422648) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (291747/16777216:ℚ) (16252497025,16252497029) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw128,![pw133,pw134,pw135,pw136]⟩

private def gap17Cap : ℚ := 4*(pw125.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw125 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw40.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101111110 : Fin 3 → ℚ := ![(1582723/524288:ℚ), (-12665/1048576:ℚ), (655057/16777216:ℚ)]

private def mixed_1101111110 : ℚ := (-176451/65536:ℚ)

private def form_1101111110 : CornerBilinear := cornerBilinearOf 2 shift_1101111110 mixed_1101111110

private theorem check_1101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111110) (cross:=mixed_1101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111110) (ps:=profiles) box_1101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt21 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw105,pw127,pw114] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1101111111 : RayRectangle := box_110111111.half true true

private def pw137 := cornerPower qLo qHi (16599949/16777216:ℚ) (9833052153935,9833052153939) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (16954483/16777216:ℚ) (10167982905735,10167982905739) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (177267/16777216:ℚ) (7378503376,7378503380) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw137,pw138,pw139,pw139]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw71.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101111111 : Fin 3 → ℚ := ![(3495791/1048576:ℚ), (-27637/262144:ℚ), (1061651/8388608:ℚ)]

private def mixed_1101111111 : ℚ := (-99237/32768:ℚ)

private def form_1101111111 : CornerBilinear := cornerBilinearOf 2 shift_1101111111 mixed_1101111111

private theorem check_1101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111111) (cross:=mixed_1101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111111) (ps:=profiles) box_1101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw115,pw126,pw127] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111111 :=
  adaptiveCornerCheck_split box_110111111 true check_1101111110 check_1101111111

private theorem check_11011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_split box_11011111 false check_110111110 check_110111111

private theorem check_1101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_split box_1101111 false check_11011110 check_11011111

private theorem check_110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 true check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw140 := cornerPower qLo qHi (6099837/8388608:ℚ) (6035122522124,6035122522147) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (6483075/8388608:ℚ) (6647045661884,6647045661905) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (4385923/8388608:ℚ) (3577904616282,3577904616310) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (191619/8388608:ℚ) (25042529051,25042529055) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (29340797/33554432:ℚ) (8084098178515,8084098178530) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (29379459/33554432:ℚ) (8100988203596,8100988203610) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (12602243/33554432:ℚ) (2117932973760,2117932973785) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (4213635/33554432:ℚ) (373079528215,373079528227) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw17,pw75,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(-581185/4194304:ℚ), (-2156981/4194304:ℚ), (7036255/16777216:ℚ)]

private def mixed_111000 : ℚ := (352459/262144:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 2 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw73,pw48,pw148] (by decide +kernel) (gx:=gap2Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw149 := cornerPower qLo qHi (30410929/33554432:ℚ) (8556380279923,8556380279934) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (28309327/33554432:ℚ) (7638314196631,7638314196648) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (19920719/33554432:ℚ) (4376161622799,4376161622827) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (11532111/33554432:ℚ) (1840048564976,1840048565000) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw12,pw75,![pw149,pw150,pw151,pw152]⟩

private def shift_111001 : Fin 3 → ℚ := ![(-492463/4194304:ℚ), (-976345/2097152:ℚ), (6947533/16777216:ℚ)]

private def mixed_111001 : ℚ := (1205545/1048576:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 2 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt11 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw73,pw46,pw85] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw153 := cornerPower qLo qHi (29176167/33554432:ℚ) (8012323082721,8012323082736) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (29544089/33554432:ℚ) (8173054603209,8173054603223) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (8572569/33554432:ℚ) (1149978083470,1149978083490) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (183961/33554432:ℚ) (2608324019,2608324022) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw27,pw75,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (31477597/33554432:ℚ) (9036909899097,9036909899106) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (31436963/33554432:ℚ) (9018427305396,9018427305406) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (6271139/33554432:ℚ) (700660804270,700660804286) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (2076835/33554432:ℚ) (121566494834,121566494841) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw27,pw95,![pw157,pw158,pw159,pw160]⟩

private def gap20Cap : ℚ := 4*(pw104.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw104 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11101000 : Fin 3 → ℚ := ![(2416079/2097152:ℚ), (-87565/2097152:ℚ), (545351/8388608:ℚ)]

private def mixed_11101000 : ℚ := (-116713/262144:ℚ)

private def form_11101000 : CornerBilinear := cornerBilinearOf 2 shift_11101000 mixed_11101000

private theorem check_11101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000) (cross:=mixed_11101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000) (ps:=profiles) box_11101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt21 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw84,pw117,pw114] (by decide +kernel) (gx:=gap20Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def box_1110100100 : RayRectangle := box_111010010.half true false

private def pw161 := cornerPower qLo qHi (31437637/33554432:ℚ) (9018733764013,9018733764022) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (31476923/33554432:ℚ) (9036603212674,9036603212684) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (4213947/33554432:ℚ) (373123313431,373123313443) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (19643/33554432:ℚ) (75256154,75256157) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw104,pw95,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (32516039/33554432:ℚ) (9513968002729,9513968002735) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (32495673/33554432:ℚ) (9504525019720,9504525019726) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3135545/33554432:ℚ) (233550709050,233550709059) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1038393/33554432:ℚ) (40520649629,40520649634) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw104,pw128,![pw165,pw166,pw167,pw168]⟩

private def gap21Cap : ℚ := 4*(pw125.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw125 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100100 : Fin 3 → ℚ := ![(415363/524288:ℚ), (-12665/1048576:ℚ), (655057/16777216:ℚ)]

private def mixed_1110100100 : ℚ := (-17161/65536:ℚ)

private def form_1110100100 : CornerBilinear := cornerBilinearOf 2 shift_1110100100 mixed_1110100100

private theorem check_1110100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100100) (cross:=mixed_1110100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100100) (ps:=profiles) box_1110100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt27 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw105,pw106,pw126] (by decide +kernel) (gx:=gap21Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1110100101 : RayRectangle := box_111010010.half true true

private def box_11101001010 : RayRectangle := box_1110100101.half false false

private def pw169 := cornerPower qLo qHi (32360673/33554432:ℚ) (9442017925066,9442017925073) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (32651039/33554432:ℚ) (9576650106255,9576650106261) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (2242335/33554432:ℚ) (137274784655,137274784662) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (145183/33554432:ℚ) (1792303501,1792303504) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw125,pw128,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (16726547/16777216:ℚ) (9952174725047,9952174725050) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (16827885/16777216:ℚ) (10047909840229,10047909840232) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (574957/16777216:ℚ) (47631686549,47631686553) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw125,pw0,![pw173,pw174,pw175,pw175]⟩

private def pw176 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap22Cap : ℚ := 4*(pw176.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw176 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw177 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_11101001010 : Fin 3 → ℚ := ![(-199039/131072:ℚ), (-27637/262144:ℚ), (1061651/8388608:ℚ)]

private def mixed_11101001010 : ℚ := (66703/32768:ℚ)

private def form_11101001010 : CornerBilinear := cornerBilinearOf 2 shift_11101001010 mixed_11101001010

private theorem check_11101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001010) (cross:=mixed_11101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001010) (ps:=profiles) box_11101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw177,pw127,pw126] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11101001011 : RayRectangle := box_1110100101.half false true

private def pw178 := cornerPower qLo qHi (33535473/33554432:ℚ) (9991046089599,9991046089602) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (33573391/33554432:ℚ) (10008956870305,10008956870308) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (2116111/33554432:ℚ) (125230427693,125230427700) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw104,pw0,![pw178,pw179,pw180,pw180]⟩

private def pw181 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw181.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101001011 : Fin 3 → ℚ := ![(-725883/524288:ℚ), (-3651/32768:ℚ), (2053029/16777216:ℚ)]

private def mixed_11101001011 : ℚ := (72987/32768:ℚ)

private def form_11101001011 : CornerBilinear := cornerBilinearOf 2 shift_11101001011 mixed_11101001011

private theorem check_11101001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001011) (cross:=mixed_11101001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001011) (ps:=profiles) box_11101001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt35 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw177,pw127,pw127] (by decide +kernel) (gx:=gap23Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_1110100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100101 :=
  adaptiveCornerCheck_split box_1110100101 false check_11101001010 check_11101001011

private theorem check_111010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010010 :=
  adaptiveCornerCheck_split box_111010010 true check_1110100100 check_1110100101

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw182 := cornerPower qLo qHi (33533355/33554432:ℚ) (9990045989545,9990045989548) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (33575509/33554432:ℚ) (10009957668630,10009957668633) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (4215381/33554432:ℚ) (373324581408,373324581419) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw182,pw183,pw184,pw184]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw126.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010011 : Fin 3 → ℚ := ![(357035/524288:ℚ), (-21381/1048576:ℚ), (358937/16777216:ℚ)]

private def mixed_111010011 : ℚ := (21039/65536:ℚ)

private def form_111010011 : CornerBilinear := cornerBilinearOf 2 shift_111010011 mixed_111010011

private theorem check_111010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010011) (cross:=mixed_111010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010011) (ps:=profiles) box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt33 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw177,pw148,pw106] (by decide +kernel) (gx:=gap24Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw185 := cornerPower qLo qHi (15738797/16777216:ℚ) (9036908534015,9036908534025) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (15718483/16777216:ℚ) (9018428669447,9018428669456) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (5232723/16777216:ℚ) (1577689066606,1577689066628) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (3135571/16777216:ℚ) (700661335524,700661335539) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw17,pw95,![pw185,pw186,pw187,pw188]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw114.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_11101010 : Fin 3 → ℚ := ![(236181/524288:ℚ), (-368911/2097152:ℚ), (2562057/16777216:ℚ)]

private def mixed_11101010 : ℚ := (164633/262144:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 2 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt30 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw71,pw189,pw148] (by decide +kernel) (gx:=gap25Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw190 := cornerPower qLo qHi (33529789/33554432:ℚ) (9988362240730,9988362240733) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33579075/33554432:ℚ) (10011642760008,10011642760011) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (8413251/33554432:ℚ) (1116289003249,1116289003268) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw190,pw191,pw192,pw192]⟩

private def shift_11101011 : Fin 3 → ℚ := ![(1036107/1048576:ℚ), (37831/2097152:ℚ), (-285137/16777216:ℚ)]

private def mixed_11101011 : ℚ := (3563/262144:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 2 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw177,pw58,pw117] (by decide +kernel) (gx:=gap25Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw193 := cornerPower qLo qHi (124653/131072:ℚ) (9234989790191,9234989790199) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (121107/131072:ℚ) (8822086460003,8822086460013) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (71955/131072:ℚ) (3865433292454,3865433292481) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (55571/131072:ℚ) (2566522981157,2566522981184) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw12,pw95,![pw193,pw194,pw195,pw196]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(-86897/524288:ℚ), (-676203/2097152:ℚ), (5146681/16777216:ℚ)]

private def mixed_1110110 : ℚ := (318279/262144:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 2 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt40 pt31 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw71,pw14,pw94] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw197 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (31477589/33554432:ℚ) (9036906258880,9036906258889) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (31436971/33554432:ℚ) (9018430942865,9018430942874) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (14659755/33554432:ℚ) (2691601405100,2691601405127) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (10465451/33554432:ℚ) (1577690261289,1577690261311) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw197,pw95,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (33526609/33554432:ℚ) (9986860836870,9986860836873) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (33582255/33554432:ℚ) (10013145537759,10013145537762) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (12610735/33554432:ℚ) (2120195423380,2120195423405) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw197,pw0,![pw202,pw203,pw204,pw204]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw38.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101110 : Fin 3 → ℚ := ![(518733/524288:ℚ), (38607/2097152:ℚ), (-290573/16777216:ℚ)]

private def mixed_11101110 : ℚ := (3175/262144:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 2 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw177,pw94,pw189] (by decide +kernel) (gx:=gap26Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def box_111011110 : RayRectangle := box_11101111.half true false

private def pw205 := cornerPower qLo qHi (16258015/16777216:ℚ) (9513963828988,9513963828994) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (16247841/16777216:ℚ) (9504529191932,9504529191938) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (6810657/16777216:ℚ) (2395731956826,2395731956852) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (5762081/16777216:ℚ) (1838038711548,1838038711572) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw197,pw128,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (16297287/16777216:ℚ) (9550414254789,9550414254795) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (16208569/16777216:ℚ) (9468143576460,9468143576466) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (8868537/16777216:ℚ) (3640614874658,3640614874686) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (7819961/16777216:ℚ) (2982364128986,2982364129014) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw12,pw128,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw213.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw213 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw214 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_111011110 : Fin 3 → ℚ := ![(-3306917/2097152:ℚ), (-527485/524288:ℚ), (2006251/2097152:ℚ)]

private def mixed_111011110 : ℚ := (355035/131072:ℚ)

private def form_111011110 : CornerBilinear := cornerBilinearOf 2 shift_111011110 mixed_111011110

private theorem check_111011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011110) (cross:=mixed_111011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011110) (ps:=profiles) box_111011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt42 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw84,pw28,pw214] (by decide +kernel) (gx:=gap27Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_111011111 : RayRectangle := box_11101111.half true true

private def pw215 := cornerPower qLo qHi (33629441/33554432:ℚ) (10035454082228,10035454082231) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (33479423/33554432:ℚ) (9964592249027,9964592249030) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (16702207/33554432:ℚ) (3309743624120,3309743624148) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw215,pw216,pw217,pw217]⟩

private def shift_111011111 : Fin 3 → ℚ := ![(148933/131072:ℚ), (110861/1048576:ℚ), (-1437457/16777216:ℚ)]

private def mixed_111011111 : ℚ := (-759/4096:ℚ)

private def form_111011111 : CornerBilinear := cornerBilinearOf 2 shift_111011111 mixed_111011111

private theorem check_111011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011111) (cross:=mixed_111011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011111) (ps:=profiles) box_111011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw177,pw48,pw62] (by decide +kernel) (gx:=gap27Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_split box_11101111 true check_111011110 check_111011111

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw218 := cornerPower qLo qHi (32259583/33554432:ℚ) (9395311426677,9395311426684) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (26460673/33554432:ℚ) (6862979377117,6862979377138) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (34849281/33554432:ℚ) (10618496140008,10618496140015) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw75,![pw218,pw219,pw220,pw219]⟩

private def shift_11110 : Fin 3 → ℚ := ![(5773451/8388608:ℚ), (202899/4194304:ℚ), (47289/4194304:ℚ)]

private def mixed_11110 : ℚ := (255501/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt31 pt12 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw57,pw74,pw56] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw221 := cornerPower qLo qHi (15793481/16777216:ℚ) (9086724495959,9086724495968) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (13566647/16777216:ℚ) (7141531829707,7141531829726) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (9372343/16777216:ℚ) (3973816451568,3973816451595) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw221,pw222,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (16334291/16777216:ℚ) (9584806678871,9584806678877) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (15122989/16777216:ℚ) (8482938315027,8482938315039) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (13025837/16777216:ℚ) (6695608082107,6695608082128) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (10928685/16777216:ℚ) (5069394394551,5069394394577) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw75,pw95,![pw224,pw225,pw226,pw227]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(506557/4194304:ℚ), (-240325/2097152:ℚ), (2743215/16777216:ℚ)]

private def mixed_1111100 : ℚ := (418619/524288:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt42 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw71,pw56,pw41] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw228 := cornerPower qLo qHi (513749/524288:ℚ) (9683276425608,9683276425613) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (469291/524288:ℚ) (8389178065670,8389178065683) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (534827/524288:ℚ) (10320469978150,10320469978155) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw95,![pw228,pw229,pw230,pw229]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(754081/4194304:ℚ), (-368269/2097152:ℚ), (2000643/16777216:ℚ)]

private def mixed_1111101 : ℚ := (461267/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt48 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw73,pw115,pw73] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def box_111111000 : RayRectangle := box_11111100.half false false

private def pw231 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (32418425/33554432:ℚ) (9468739365825,9468739365831) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (30496135/33554432:ℚ) (8594408427665,8594408427676) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (22107527/33554432:ℚ) (5161659798973,5161659798998) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (17913223/33554432:ℚ) (3698086021637,3698086021665) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw231,pw95,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (16462171/16777216:ℚ) (9704012354615,9704012354620) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (16043685/16777216:ℚ) (9315941088814,9315941088822) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (10800805/16777216:ℚ) (4975698948921,4975698948947) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (9752229/16777216:ℚ) (4232115066902,4232115066929) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw231,pw128,![pw236,pw237,pw238,pw239]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw62.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111000 : Fin 3 → ℚ := ![(-894951/2097152:ℚ), (-172393/524288:ℚ), (200067/524288:ℚ)]

private def mixed_111111000 : ℚ := (177489/131072:ℚ)

private def form_111111000 : CornerBilinear := cornerBilinearOf 2 shift_111111000 mixed_111111000

private theorem check_111111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111000) (cross:=mixed_111111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111000) (ps:=profiles) box_111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt46 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw84,pw39,pw14] (by decide +kernel) (gx:=gap28Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_111111001 : RayRectangle := box_11111100.half false true

private def pw240 := cornerPower qLo qHi (16574275/16777216:ℚ) (9808958782664,9808958782668) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (15931581/16777216:ℚ) (9212979941297,9212979941305) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (12785853/16777216:ℚ) (6501146834455,6501146834477) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (11737277/16777216:ℚ) (5676609755751,5676609755775) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw75,pw128,![pw240,pw241,pw242,pw243]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw13.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw244 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_111111001 : Fin 3 → ℚ := ![(1483709/2097152:ℚ), (206457/524288:ℚ), (-1372789/4194304:ℚ)]

private def mixed_111111001 : ℚ := (25949/131072:ℚ)

private def form_111111001 : CornerBilinear := cornerBilinearOf 2 shift_111111001 mixed_111111001

private theorem check_111111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111001) (cross:=mixed_111111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111001) (ps:=profiles) box_111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw84,pw244,pw46] (by decide +kernel) (gx:=gap29Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_11111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_split box_11111100 false check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw245 := cornerPower qLo qHi (8444733/8388608:ℚ) (10106251163454,10106251163458) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (8332483/8388608:ℚ) (9894163867867,9894163867871) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (5186755/8388608:ℚ) (4667336105277,4667336105304) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw231,pw0,![pw245,pw246,pw247,pw247]⟩

private def shift_111111010 : Fin 3 → ℚ := ![(-936771/2097152:ℚ), (-707399/1048576:ℚ), (11841339/16777216:ℚ)]

private def mixed_111111010 : ℚ := (180277/131072:ℚ)

private def form_111111010 : CornerBilinear := cornerBilinearOf 2 shift_111111010 mixed_111111010

private theorem check_111111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111010) (cross:=mixed_111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111010) (ps:=profiles) box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw105,pw41,pw13] (by decide +kernel) (gx:=gap28Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw248 := cornerPower qLo qHi (16898667/16777216:ℚ) (10114978814615,10114978814619) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (16655765/16777216:ℚ) (9885507044692,9885507044695) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (12461461/16777216:ℚ) (6241667272127,6241667272150) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw75,pw0,![pw248,pw249,pw250,pw250]⟩

private def shift_111111011 : Fin 3 → ℚ := ![(-607073/1048576:ℚ), (-208761/262144:ℚ), (6614107/8388608:ℚ)]

private def mixed_111111011 : ℚ := (102903/65536:ℚ)

private def form_111111011 : CornerBilinear := cornerBilinearOf 2 shift_111111011 mixed_111111011

private theorem check_111111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111011) (cross:=mixed_111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111011) (ps:=profiles) box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw105,pw244,pw29] (by decide +kernel) (gx:=gap29Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw251 := cornerPower qLo qHi (33679935/33554432:ℚ) (10059346867953,10059346867956) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (31331777/33554432:ℚ) (8970647789973,8970647789983) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (33428929/33554432:ℚ) (9940782836754,9940782836757) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw128,![pw251,pw252,pw253,pw252]⟩

private def shift_11111110 : Fin 3 → ℚ := ![(1057923/524288:ℚ), (1528701/1048576:ℚ), (-10989527/8388608:ℚ)]

private def mixed_11111110 : ℚ := (-320031/262144:ℚ)

private def form_11111110 : CornerBilinear := cornerBilinearOf 2 shift_11111110 mixed_11111110

private theorem check_11111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111110) (cross:=mixed_11111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111110) (ps:=profiles) box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt54 pt51 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw84,pw177,pw71] (by decide +kernel) (gx:=gap11Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def pw254 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw254,pw255,pw255,pw255]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(4626357/2097152:ℚ), (1517751/1048576:ℚ), (-5453701/4194304:ℚ)]

private def mixed_11111111 : ℚ := (-372653/262144:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 2 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw105,pw105,pw84] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 true check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(19/40:ℚ), (321/800:ℚ), (99/1600:ℚ), (99/1600:ℚ)], ![(19/40:ℚ), (321/800:ℚ), (3/32:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (93/200:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (87/1600:ℚ), (87/1600:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (63/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(30890087/250000000:ℚ), (43793991/100000000:ℚ), (219249871/500000000:ℚ)], ![(30890087/250000000:ℚ), (419243151/1000000000:ℚ), (457196501/1000000000:ℚ)], ![(59763983/1000000000:ℚ), (94690907/200000000:ℚ), (233390741/500000000:ℚ)], ![(10827691/100000000:ℚ), (88962853/200000000:ℚ), (17876353/40000000:ℚ)], ![(4329741/40000000:ℚ), (84850791/200000000:ℚ), (11687563/25000000:ℚ)], ![(59763919/1000000000:ℚ), (473309511/1000000000:ℚ), (46692657/100000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamLowStrip1111Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (137/400:ℚ), (51/400:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (137/400:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (57/160:ℚ), (91/800:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (333/800:ℚ), (91/800:ℚ), (3/100:ℚ)], ![(363/800:ℚ), (137/400:ℚ), (91/800:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (91/800:ℚ), (67/800:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (67/400:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (317/800:ℚ), (91/800:ℚ), (3/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(42115201/200000000:ℚ), (15541599/40000000:ℚ), (20044201/50000000:ℚ)], ![(107570951/500000000:ℚ), (355358041/1000000000:ℚ), (429500057/1000000000:ℚ)], ![(99593899/500000000:ℚ), (396348353/1000000000:ℚ), (404463849/1000000000:ℚ)], ![(141162521/1000000000:ℚ), (211557737/500000000:ℚ), (87144401/200000000:ℚ)], ![(4017477/20000000:ℚ), (78583381/200000000:ℚ), (81241849/200000000:ℚ)], ![(24244317/125000000:ℚ), (78919249/200000000:ℚ), (411449219/1000000000:ℚ)], ![(193905711/1000000000:ℚ), (178583409/500000000:ℚ), (448927471/1000000000:ℚ)], ![(70682311/500000000:ℚ), (407855367/1000000000:ℚ), (450780011/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(19/40:ℚ), (321/800:ℚ), (99/1600:ℚ), (99/1600:ℚ)], ![(19/40:ℚ), (321/800:ℚ), (3/32:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (93/200:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (87/1600:ℚ), (87/1600:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (63/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(30890087/250000000:ℚ), (43793991/100000000:ℚ), (219249871/500000000:ℚ)], ![(30890087/250000000:ℚ), (419243151/1000000000:ℚ), (457196501/1000000000:ℚ)], ![(59763983/1000000000:ℚ), (94690907/200000000:ℚ), (233390741/500000000:ℚ)], ![(10827691/100000000:ℚ), (88962853/200000000:ℚ), (17876353/40000000:ℚ)], ![(4329741/40000000:ℚ), (84850791/200000000:ℚ), (11687563/25000000:ℚ)], ![(59763919/1000000000:ℚ), (473309511/1000000000:ℚ), (46692657/100000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip0111Chart0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip1111Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

