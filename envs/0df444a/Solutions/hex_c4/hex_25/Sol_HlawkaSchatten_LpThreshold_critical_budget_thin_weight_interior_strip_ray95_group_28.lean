-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_28
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:06:31.988689+00:00
-- url     : https://prove2.me/submissions/99223ff8-3f72-43d0-a1df-b1d7382fb459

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

namespace HlawkaSeamThinStrip011Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)],![(314103327/1000000000:ℚ), (38695839/125000000:ℚ), (376329961/1000000000:ℚ)]⟩,
  ⟨![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)],![(62324121/200000000:ℚ), (309353847/1000000000:ℚ), (94756387/250000000:ℚ)]⟩,
  ⟨![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)],![(232671309/1000000000:ℚ), (77480999/200000000:ℚ), (23745231/62500000:ℚ)]⟩,
  ⟨![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)],![(118511039/500000000:ℚ), (47721421/125000000:ℚ), (190603277/500000000:ℚ)]⟩,
  ⟨![(309/800:ℚ), (309/800:ℚ), (79/400:ℚ), (3/100:ℚ)],![(3449207/15625000:ℚ), (49174327/125000000:ℚ), (48232017/125000000:ℚ)]⟩,
  ⟨![(317/800:ℚ), (317/800:ℚ), (79/400:ℚ), (1/100:ℚ)],![(205458353/1000000000:ℚ), (198839289/500000000:ℚ), (396863069/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)],![(288625631/1000000000:ℚ), (70726397/250000000:ℚ), (428468781/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)],![(281464849/1000000000:ℚ), (282196833/1000000000:ℚ), (218169159/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (133/400:ℚ), (79/400:ℚ), (3/100:ℚ)],![(111195039/500000000:ℚ), (69365723/200000000:ℚ), (430781307/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (141/400:ℚ), (79/400:ℚ), (1/100:ℚ)],![(102830287/500000000:ℚ), (356727639/1000000000:ℚ), (437611787/1000000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (13190719/33554432:ℚ) (2276811886219,2276811886245) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (53918145/33554432:ℚ) (21206968001675,21206968001785) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (4952829/33554432:ℚ) (482014512392,482014512405) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (21730045/33554432:ℚ) (5022669354726,5022669354752) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (45378819/33554432:ℚ) (16135922902225,16135922902280) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (681553/4194304:ℚ) (561320060921,561320060935) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (3512751/4194304:ℚ) (7549844631454,7549844631471) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (4875857/4194304:ℚ) (12695282540666,12695282540690) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (327557/33554432:ℚ) (6508659097,6508659100) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16449659/33554432:ℚ) (3230775025350,3230775025378) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (17104773/33554432:ℚ) (3437069702488,3437069702515) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (33226875/33554432:ℚ) (9845718968914,9845718968918) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(13954739/16777216:ℚ), (5334839/8388608:ℚ), (2608627/8388608:ℚ)]

private def mixed_000 : ℚ := (2457909/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 1 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw21 := cornerPower qLo qHi (1796539/33554432:ℚ) (96608688085,96608688091) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (26962363/33554432:ℚ) (7070356901419,7070356901438) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (40146501/33554432:ℚ) (13288167846757,13288167846785) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (954741/16777216:ℚ) (106410449741,106410449747) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9343349/16777216:ℚ) (3954349701436,3954349701463) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (15822475/16777216:ℚ) (9113178395150,9113178395159) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw26,pw25]⟩

private def pw27 := cornerPower qLo qHi (30313/33554432:ℚ) (149686422,149686425) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (25135511/33554432:ℚ) (6326261806310,6326261806333) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (25196137/33554432:ℚ) (6350463374830,6350463374852) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (16746903/33554432:ℚ) (3323792701483,3323792701511) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw32.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_00100 : Fin 3 → ℚ := ![(7778251/8388608:ℚ), (14196751/16777216:ℚ), (867751/1048576:ℚ)]

private def mixed_00100 : ℚ := (1216495/2097152:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 1 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw37 := cornerPower qLo qHi (307821/33554432:ℚ) (5898146324,5898146327) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (33246611/33554432:ℚ) (9854989647016,9854989647020) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (33862253/33554432:ℚ) (10145790624064,10145790624068) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (2308479/33554432:ℚ) (143747932829,143747932836) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (31245953/33554432:ℚ) (8931732675785,8931732675795) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (19085695/33554432:ℚ) (4089006094634,4089006094662) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (14468737/33554432:ℚ) (2636226113435,2636226113462) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw40,pw41,pw42,pw43]⟩

private def gap3Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_00101 : Fin 3 → ℚ := ![(3193975/4194304:ℚ), (12468079/16777216:ℚ), (435583/1048576:ℚ)]

private def mixed_00101 : ℚ := (-86903/1048576:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 1 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw47 := cornerPower qLo qHi (665877/8388608:ℚ) (180331784739,180331784747) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (5625579/8388608:ℚ) (5308515273145,5308515273170) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (2763029/8388608:ℚ) (1720146838495,1720146838518) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (7722731/8388608:ℚ) (8771416705912,8771416705922) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw47,pw48,pw49,pw50]⟩

private def gap4Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(5359257/8388608:ℚ), (11777757/16777216:ℚ), (1858353/4194304:ℚ)]

private def mixed_00110 : ℚ := (-99039/524288:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw51,pw52,pw45] (by decide +kernel) (gx:=gap4Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw53 := cornerPower qLo qHi (1406655/33554432:ℚ) (65556448278,65556448283) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (23759169/33554432:ℚ) (5786081807225,5786081807249) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (18183871/33554432:ℚ) (3787034405080,3787034405108) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw53,pw54,pw55,pw54]⟩

private def pw56 := cornerPower qLo qHi (3451265/33554432:ℚ) (271906180569,271906180579) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (30103167/33554432:ℚ) (8419542766655,8419542766667) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (11839873/33554432:ℚ) (1918485191450,1918485191475) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (21714559/33554432:ℚ) (5016997283598,5016997283625) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1525759/2097152:ℚ), (12183165/16777216:ℚ), (1191625/2097152:ℚ)]

private def mixed_001110 : ℚ := (58389/262144:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 1 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw61,pw62,pw63] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def pw64 := cornerPower qLo qHi (3087295/16777216:ℚ) (683640632931,683640632947) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (13689921/16777216:ℚ) (7244656021553,7244656021572) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw64,pw65,pw64,pw65]⟩

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(1470979/4194304:ℚ), (5301313/8388608:ℚ), (341611/2097152:ℚ)]

private def mixed_001111 : ℚ := (-183309/131072:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 1 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw67,pw36,pw61] (by decide +kernel) (gx:=gap3Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def pw68 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw68,pw68,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (5248335/8388608:ℚ) (4755468391136,4755468391163) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (3140273/8388608:ℚ) (2106982104753,2106982104778) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (11528881/8388608:ℚ) (16553086042577,16553086042636) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw70,pw71,pw71,pw72]⟩

private def gap5Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_01 : Fin 3 → ℚ := ![(979233/8388608:ℚ), (5301313/8388608:ℚ), (2575101/8388608:ℚ)]

private def mixed_01 : ℚ := (-1148823/2097152:ℚ)

private def form_01 : CornerBilinear := cornerBilinearOf 1 shift_01 mixed_01

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01) (cross:=mixed_01)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01) (ps:=profiles) box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw73,pw73,pw74] (by decide +kernel) (gx:=gap5Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half true false

private def box_1000000 : RayRectangle := box_100000.half false false

private def pw75 := cornerPower qLo qHi (1122681/8388608:ℚ) (412705837797,412705837809) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (8314503/8388608:ℚ) (9860346556182,9860346556186) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (8462713/8388608:ℚ) (10140376986070,10140376986074) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw75,pw76,pw77,pw75]⟩

private def pw78 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (396255/16777216:ℚ) (26404013964,26404013968) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (16380961/16777216:ℚ) (9628247946992,9628247946997) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (12979167/16777216:ℚ) (6657625402052,6657625402073) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (3798049/16777216:ℚ) (949394367815,949394367833) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw78,pw7,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (2269013/16777216:ℚ) (419617089614,419617089626) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16605355/16777216:ℚ) (9838128111523,9838128111527) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (12754773/16777216:ℚ) (6476117385580,6476117385602) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1925291/16777216:ℚ) (323430510322,323430510333) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw78,pw31,![pw83,pw84,pw85,pw86]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw51.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap7Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1000000 : Fin 3 → ℚ := ![(3709615/4194304:ℚ), (14530639/16777216:ℚ), (-336203/2097152:ℚ)]

private def mixed_1000000 : ℚ := (437387/524288:ℚ)

private def form_1000000 : CornerBilinear := cornerBilinearOf 1 shift_1000000 mixed_1000000

private theorem check_1000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000000) (cross:=mixed_1000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000000) (ps:=profiles) box_1000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw45,pw88,pw32] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1000001 : RayRectangle := box_100000.half false true

private def pw89 := cornerPower qLo qHi (2297531/16777216:ℚ) (428006762772,428006762784) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (16576837/16777216:ℚ) (9811362072336,9811362072341) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (8588987/16777216:ℚ) (3460412342501,3460412342529) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (6091077/16777216:ℚ) (2007130440986,2007130441011) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw89,pw90,pw91,pw92]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1000001 : Fin 3 → ℚ := ![(2678335/4194304:ℚ), (11436799/16777216:ℚ), (2728435/2097152:ℚ)]

private def mixed_1000001 : ℚ := (1458933/524288:ℚ)

private def form_1000001 : CornerBilinear := cornerBilinearOf 1 shift_1000001 mixed_1000001

private theorem check_1000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000001) (cross:=mixed_1000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000001) (ps:=profiles) box_1000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt8 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw45,pw62,pw93] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100000 :=
  adaptiveCornerCheck_split box_100000 false check_1000000 check_1000001

private def box_100001 : RayRectangle := box_10000.half true true

private def pw94 := cornerPower qLo qHi (1014983/4194304:ℚ) (1055223139377,1055223139396) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (4227897/4194304:ℚ) (10127239782371,10127239782374) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (4160711/4194304:ℚ) (9873354956261,9873354956265) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw94,pw95,pw96,pw94]⟩

private def pw97 := cornerPower qLo qHi (1095255/4194304:ℚ) (1190522427425,1190522427445) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4147625/4194304:ℚ) (9824182348083,9824182348087) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (2143831/4194304:ℚ) (3451691693388,3451691693415) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1001897/4194304:ℚ) (1033741485309,1033741485327) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw97,pw98,pw99,pw100]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw60.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_100001 : Fin 3 → ℚ := ![(2205527/2097152:ℚ), (2097829/2097152:ℚ), (-162979/131072:ℚ)]

private def mixed_100001 : ℚ := (-268919/524288:ℚ)

private def form_100001 : CornerBilinear := cornerBilinearOf 1 shift_100001 mixed_100001

private theorem check_100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100001) (cross:=mixed_100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100001) (ps:=profiles) box_100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw88,pw88,pw102] (by decide +kernel) (gx:=gap1Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_split box_10000 true check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def box_100010 : RayRectangle := box_10001.half false false

private def pw103 := cornerPower qLo qHi (13207647/33554432:ℚ) (2281444715274,2281444715300) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (37124001/33554432:ℚ) (11737824043059,11737824043075) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (29984863/33554432:ℚ) (8367159209495,8367159209508) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw103,pw104,pw105,pw103]⟩

private def pw106 := cornerPower qLo qHi (1088453/4194304:ℚ) (1178825071867,1178825071887) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (4154427/4194304:ℚ) (9849730575172,9849730575176) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (3185605/4194304:ℚ) (6466179125552,6466179125574) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (39877/4194304:ℚ) (6241730317,6241730320) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw78,pw15,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (7432589/16777216:ℚ) (2751625410581,2751625410608) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (17733235/16777216:ℚ) (10918098142192,10918098142201) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (11626893/16777216:ℚ) (5592227914357,5592227914382) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (3238285/16777216:ℚ) (737386424137,737386424153) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw78,pw3,![pw110,pw111,pw112,pw113]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_100010 : Fin 3 → ℚ := ![(4676315/4194304:ℚ), (15673179/16777216:ℚ), (-5172563/4194304:ℚ)]

private def mixed_100010 : ℚ := (-1069771/1048576:ℚ)

private def form_100010 : CornerBilinear := cornerBilinearOf 1 shift_100010 mixed_100010

private theorem check_100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100010) (cross:=mixed_100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100010) (ps:=profiles) box_100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw115,pw45,pw17] (by decide +kernel) (gx:=gap6Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_100011 : RayRectangle := box_10001.half false true

private def pw116 := cornerPower qLo qHi (16792067/33554432:ℚ) (3338011179651,3338011179678) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (33539581/33554432:ℚ) (9992985954620,9992985954623) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (14851/33554432:ℚ) (48310882,48310885) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw116,pw117,pw116,pw118]⟩

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_100011 : Fin 3 → ℚ := ![(6012361/4194304:ℚ), (19681317/16777216:ℚ), (-7580669/4194304:ℚ)]

private def mixed_100011 : ℚ := (-1872473/1048576:ℚ)

private def form_100011 : CornerBilinear := cornerBilinearOf 1 shift_100011 mixed_100011

private theorem check_100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100011) (cross:=mixed_100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100011) (ps:=profiles) box_100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw120,pw62,pw32] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_split box_10001 false check_100010 check_100011

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw121 := cornerPower qLo qHi (2916831/16777216:ℚ) (624786756673,624786756688) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (15957537/16777216:ℚ) (9236781470403,9236781470411) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (5013983/16777216:ℚ) (1474444613674,1474444613696) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (9666081/16777216:ℚ) (4173014335355,4173014335383) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw31,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(1525759/2097152:ℚ), (12183165/16777216:ℚ), (-381059/2097152:ℚ)]

private def mixed_1001000 : ℚ := (-47907/262144:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 1 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt18 pt11 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw45,pw125,pw18] (by decide +kernel) (gx:=gap2Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw126 := cornerPower qLo qHi (8836279/33554432:ℚ) (1206549607214,1206549607234) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33106761/33554432:ℚ) (9789366765448,9789366765453) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (16329545/33554432:ℚ) (3193464359914,3193464359942) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw126,pw127,pw126,pw128]⟩

private def shift_1001001 : Fin 3 → ℚ := ![(1791343/4194304:ℚ), (5771605/8388608:ℚ), (16181/131072:ℚ)]

private def mixed_1001001 : ℚ := (1164361/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 1 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw45,pw119,pw125] (by decide +kernel) (gx:=gap2Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw129 := cornerPower qLo qHi (2454885/16777216:ℚ) (475389561640,475389561652) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (14322331/16777216:ℚ) (7782215735823,7782215735839) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (4552037/16777216:ℚ) (1265017040003,1265017040024) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (12225179/16777216:ℚ) (6055132545008,6055132545032) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw31,pw7,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (6780273/33554432:ℚ) (792938028014,792938028030) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (30968463/33554432:ℚ) (8806338507742,8806338507752) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (22579855/33554432:ℚ) (5337536937124,5337536937149) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw31,pw31,![pw133,pw134,pw133,pw135]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw60.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(638647/2097152:ℚ), (10408941/16777216:ℚ), (738543/2097152:ℚ)]

private def mixed_10010100 : ℚ := (255947/131072:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 1 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw52,pw102,pw51] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def pw137 := cornerPower qLo qHi (1033523/4194304:ℚ) (1085936159919,1085936159938) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (3685069/4194304:ℚ) (8145213518397,8145213518411) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (509235/4194304:ℚ) (353658263084,353658263095) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (3160781/4194304:ℚ) (6386498171542,6386498171564) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw7,pw31,![pw137,pw138,pw139,pw140]⟩

private def gap12Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101 : Fin 3 → ℚ := ![(208083/524288:ℚ), (5301313/8388608:ℚ), (1779/1048576:ℚ)]

private def mixed_10010101 : ℚ := (-223091/262144:ℚ)

private def form_10010101 : CornerBilinear := cornerBilinearOf 1 shift_10010101 mixed_10010101

private theorem check_10010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101) (cross:=mixed_10010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101) (ps:=profiles) box_10010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt12 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw61,pw101,pw73] (by decide +kernel) (gx:=gap12Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw141 := cornerPower qLo qHi (4756059/16777216:ℚ) (1356052050897,1356052050918) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (16215461/16777216:ℚ) (9474525306456,9474525306462) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (2658907/16777216:ℚ) (539514912810,539514912824) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (9924005/16777216:ℚ) (4350872637666,4350872637693) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw31,pw15,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw146 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(879769/2097152:ℚ), (11511405/16777216:ℚ), (-363921/2097152:ℚ)]

private def mixed_10010110 : ℚ := (67693/65536:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 1 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw45,pw145,pw146] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw147 := cornerPower qLo qHi (7494045/33554432:ℚ) (929257693139,929257693157) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (30254691/33554432:ℚ) (8486811800855,8486811800867) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (5396893/33554432:ℚ) (552286104751,552286104765) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (23963235/33554432:ℚ) (5865046200251,5865046200275) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw87,pw31,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (2422777/8388608:ℚ) (1396717388996,1396717389018) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (8062983/8388608:ℚ) (9391779924353,9391779924360) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (849913/8388608:ℚ) (265489489547,265489489557) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (5441543/8388608:ℚ) (5035910816609,5035910816635) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw87,pw15,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw156 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw156.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110 : Fin 3 → ℚ := ![(-99989/524288:ℚ), (79935/131072:ℚ), (434871/2097152:ℚ)]

private def mixed_100101110 : ℚ := (267391/65536:ℚ)

private def form_100101110 : CornerBilinear := cornerBilinearOf 1 shift_100101110 mixed_100101110

private theorem check_100101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110) (cross:=mixed_100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110) (ps:=profiles) box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw52,pw136,pw63] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw157 := cornerPower qLo qHi (10613449/33554432:ℚ) (1613198387316,1613198387339) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (31329591/33554432:ℚ) (8969655818769,8969655818779) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (2224841/33554432:ℚ) (135581206716,135581206723) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (22940983/33554432:ℚ) (5473469103737,5473469103762) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw157,pw158,pw159,pw160]⟩

private def gap14Cap : ℚ := 4*(pw155.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw155 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_100101111 : Fin 3 → ℚ := ![(422639/1048576:ℚ), (10854297/16777216:ℚ), (-248113/2097152:ℚ)]

private def mixed_100101111 : ℚ := (-74101/65536:ℚ)

private def form_100101111 : CornerBilinear := cornerBilinearOf 1 shift_100101111 mixed_100101111

private theorem check_100101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111) (cross:=mixed_100101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111) (ps:=profiles) box_100101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt29 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw52,pw66,pw62] (by decide +kernel) (gx:=gap14Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_10010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw162 := cornerPower qLo qHi (17147651/33554432:ℚ) (3450735743777,3450735743805) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (33183997/33554432:ℚ) (9825588797611,9825588797615) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (8759043/33554432:ℚ) (1189877078438,1189877078458) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (8018173/33554432:ℚ) (1034354191272,1034354191291) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw162,pw163,pw164,pw165]⟩

private def shift_100110 : Fin 3 → ℚ := ![(2200705/2097152:ℚ), (16459415/16777216:ℚ), (-4398413/4194304:ℚ)]

private def mixed_100110 : ℚ := (-281345/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt26 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw45,pw119,pw16] (by decide +kernel) (gx:=gap2Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def pw166 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (1623507/4194304:ℚ) (2221617874278,2221617874303) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (4143661/4194304:ℚ) (9809304910522,9809304910526) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1099219/4194304:ℚ) (1197358933893,1197358933913) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1522221/4194304:ℚ) (2005985209199,2005985209224) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw166,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (820035/2097152:ℚ) (2257647962818,2257647962844) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (2063549/2097152:ℚ) (9747231773189,9747231773194) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (295747/2097152:ℚ) (448391371504,448391371516) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1014973/2097152:ℚ) (3165619984274,3165619984302) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw31,pw166,![pw171,pw172,pw173,pw174]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw32.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100 : Fin 3 → ℚ := ![(334643/2097152:ℚ), (12719473/16777216:ℚ), (-967955/2097152:ℚ)]

private def mixed_10011100 : ℚ := (543335/262144:ℚ)

private def form_10011100 : CornerBilinear := cornerBilinearOf 1 shift_10011100 mixed_10011100

private theorem check_10011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100) (cross:=mixed_10011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100) (ps:=profiles) box_10011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt35 pt30 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw45,pw101,pw125] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_10011101 : RayRectangle := box_1001110.half true true

private def pw175 := cornerPower qLo qHi (17217623/33554432:ℚ) (3473080111473,3473080111501) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (33114025/33554432:ℚ) (9792771322388,9792771322392) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (4634711/33554432:ℚ) (433874948294,433874948306) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (12142505/33554432:ℚ) (1996786430796,1996786430821) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw31,pw3,![pw175,pw176,pw177,pw178]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw102.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011101 : Fin 3 → ℚ := ![(444263/524288:ℚ), (15627745/16777216:ℚ), (-1937379/2097152:ℚ)]

private def mixed_10011101 : ℚ := (15633/65536:ℚ)

private def form_10011101 : CornerBilinear := cornerBilinearOf 1 shift_10011101 mixed_10011101

private theorem check_10011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011101) (cross:=mixed_10011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011101) (ps:=profiles) box_10011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw45,pw101,pw16] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half false false

private def box_100111100 : RayRectangle := box_10011110.half true false

private def pw179 := cornerPower qLo qHi (6732699/16777216:ℚ) (2352413779634,2352413779660) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (16335973/16777216:ℚ) (9586371054826,9586371054832) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1489819/16777216:ℚ) (215414538011,215414538019) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (8995941/16777216:ℚ) (3723856813640,3723856813668) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw87,pw166,![pw179,pw180,pw181,pw182]⟩

private def shift_100111100 : Fin 3 → ℚ := ![(600641/524288:ℚ), (7393697/8388608:ℚ), (-921493/1048576:ℚ)]

private def mixed_100111100 : ℚ := (-20731/16384:ℚ)

private def form_100111100 : CornerBilinear := cornerBilinearOf 1 shift_100111100 mixed_100111100

private theorem check_100111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111100) (cross:=mixed_100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111100) (ps:=profiles) box_100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt36 pt32 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw45,pw66,pw18] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_100111101 : RayRectangle := box_10011110.half true true

private def pw183 := cornerPower qLo qHi (17268323/33554432:ℚ) (3489303526701,3489303526729) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (33063325/33554432:ℚ) (9769017909089,9769017909093) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (2588259/33554432:ℚ) (172323856531,172323856538) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (14188957/33554432:ℚ) (2555888700880,2555888700906) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw87,pw3,![pw183,pw184,pw185,pw186]⟩

private def shift_100111101 : Fin 3 → ℚ := ![(-44669/262144:ℚ), (13493341/16777216:ℚ), (-1411635/2097152:ℚ)]

private def mixed_100111101 : ℚ := (147069/65536:ℚ)

private def form_100111101 : CornerBilinear := cornerBilinearOf 1 shift_100111101 mixed_100111101

private theorem check_100111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111101) (cross:=mixed_100111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111101) (ps:=profiles) box_100111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw45,pw33,pw36] (by decide +kernel) (gx:=gap13Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_10011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_split box_10011110 true check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half false true

private def box_100111110 : RayRectangle := box_10011111.half true false

private def pw187 := cornerPower qLo qHi (3429187/8388608:ℚ) (2422390077075,2422390077101) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (8105149/8388608:ℚ) (9469744415603,9469744415610) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (283459/8388608:ℚ) (46580454770,46580454775) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4959421/8388608:ℚ) (4347285529946,4347285529973) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw7,pw166,![pw187,pw188,pw189,pw190]⟩

private def shift_100111110 : Fin 3 → ℚ := ![(-1215747/1048576:ℚ), (12370365/16777216:ℚ), (-1006147/2097152:ℚ)]

private def mixed_100111110 : ℚ := (670991/131072:ℚ)

private def form_100111110 : CornerBilinear := cornerBilinearOf 1 shift_100111110 mixed_100111110

private theorem check_100111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111110) (cross:=mixed_100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111110) (ps:=profiles) box_100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt38 pt33 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw45,pw60,pw146] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_100111111 : RayRectangle := box_10011111.half true true

private def pw191 := cornerPower qLo qHi (17498791/33554432:ℚ) (3563401630144,3563401630172) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (32832857/33554432:ℚ) (9661310190093,9661310190098) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (721575/33554432:ℚ) (22757528398,22757528402) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (16055641/33554432:ℚ) (3108982300729,3108982300756) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw191,pw192,pw193,pw194]⟩

private def shift_100111111 : Fin 3 → ℚ := ![(183645/262144:ℚ), (14406597/16777216:ℚ), (-1684891/2097152:ℚ)]

private def mixed_100111111 : ℚ := (10441/65536:ℚ)

private def form_100111111 : CornerBilinear := cornerBilinearOf 1 shift_100111111 mixed_100111111

private theorem check_100111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111111) (cross:=mixed_100111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111111) (ps:=profiles) box_100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw45,pw44,pw125] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_10011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_split box_10011111 true check_100111110 check_100111111

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 false check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw195 := cornerPower qLo qHi (21972439/33554432:ℚ) (5111759005708,5111759005734) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (45136425/33554432:ℚ) (15999526805374,15999526805428) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw195,pw196,pw195,pw195]⟩

private def pw197 := cornerPower qLo qHi (13184083/16777216:ℚ) (6824990113140,6824990113161) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (20370349/16777216:ℚ) (13601236087112,13601236087143) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (4795475/16777216:ℚ) (1373907505019,1373907505040) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw197,pw198,pw199,pw199]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010 : Fin 3 → ℚ := ![(5615495/8388608:ℚ), (6788135/16777216:ℚ), (-999399/4194304:ℚ)]

private def mixed_1010 : ℚ := (-811307/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt42 pt24 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw67,pw18] (by decide +kernel) (gx:=gap1Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def box_1011000 : RayRectangle := box_101100.half true false

private def pw200 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (19056209/33554432:ℚ) (4078998071427,4078998071454) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (35469743/33554432:ℚ) (10919695145249,10919695145259) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (14861905/33554432:ℚ) (2750665222690,2750665222717) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (2278993/33554432:ℚ) (140848706300,140848706307) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw200,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (21308959/33554432:ℚ) (4869282333073,4869282333100) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (33216993/33554432:ℚ) (9841078263534,9841078263538) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (8726047/33554432:ℚ) (1182780537586,1182780537606) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (3856865/33554432:ℚ) (324267360723,324267360734) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw15,pw200,![pw205,pw206,pw207,pw208]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000 : Fin 3 → ℚ := ![(1428423/524288:ℚ), (23507877/16777216:ℚ), (-1980661/1048576:ℚ)]

private def mixed_1011000 : ℚ := (-948583/262144:ℚ)

private def form_1011000 : CornerBilinear := cornerBilinearOf 1 shift_1011000 mixed_1011000

private theorem check_1011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000) (cross:=mixed_1011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000) (ps:=profiles) box_1011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt44 pt34 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw120,pw119,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1011001 : RayRectangle := box_101100.half true true

private def pw209 := cornerPower qLo qHi (21424217/33554432:ℚ) (4911092200748,4911092200774) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (37296039/33554432:ℚ) (11824154504837,11824154504854) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (13035609/33554432:ℚ) (2234523726990,2234523727016) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (4647001/33554432:ℚ) (435699891559,435699891571) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw78,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (23977855/33554432:ℚ) (5870718639303,5870718639327) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (34742401/33554432:ℚ) (10566926426597,10566926426603) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (7200639/33554432:ℚ) (872257236831,872257236848) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1187969/33554432:ℚ) (50154156087,50154156091) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw15,pw78,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw217.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw217 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011001 : Fin 3 → ℚ := ![(1722997/2097152:ℚ), (8064427/16777216:ℚ), (-109079/262144:ℚ)]

private def mixed_1011001 : ℚ := (-37611/65536:ℚ)

private def form_1011001 : CornerBilinear := cornerBilinearOf 1 shift_1011001 mixed_1011001

private theorem check_1011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011001) (cross:=mixed_1011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011001) (ps:=profiles) box_1011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw115,pw114,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half true true

private def pw218 := cornerPower qLo qHi (14603599/16777216:ℚ) (8025833850742,8025833850757) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (18950833/16777216:ℚ) (12129917401613,12129917401632) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (2020687/16777216:ℚ) (349196132679,349196132690) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw218,pw219,pw220,pw220]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw51.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw221 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_101101 : Fin 3 → ℚ := ![(156053/262144:ℚ), (3394967/8388608:ℚ), (-1320433/4194304:ℚ)]

private def mixed_101101 : ℚ := (-142697/524288:ℚ)

private def form_101101 : CornerBilinear := cornerBilinearOf 1 shift_101101 mixed_101101

private theorem check_101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101101) (cross:=mixed_101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101101) (ps:=profiles) box_101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt43 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw221,pw46,pw17,pw145] (by decide +kernel) (gx:=gap2Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half false false

private def box_1011100 : RayRectangle := box_101110.half true false

private def box_10111000 : RayRectangle := box_1011100.half true false

private def pw222 := cornerPower qLo qHi (5337831/8388608:ℚ) (4884634911366,4884634911392) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (8293657/8388608:ℚ) (9821192305947,9821192305951) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1143527/8388608:ℚ) (424917426422,424917426434) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (2002201/8388608:ℚ) (1032439240497,1032439240516) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw31,pw200,![pw222,pw223,pw224,pw225]⟩

private def shift_10111000 : Fin 3 → ℚ := ![(119797/131072:ℚ), (15913997/16777216:ℚ), (-1004471/1048576:ℚ)]

private def mixed_10111000 : ℚ := (27607/262144:ℚ)

private def form_10111000 : CornerBilinear := cornerBilinearOf 1 shift_10111000 mixed_10111000

private theorem check_10111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111000) (cross:=mixed_10111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111000) (ps:=profiles) box_10111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt45 pt37 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw45,pw101,pw102] (by decide +kernel) (gx:=gap11Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_10111001 : RayRectangle := box_1011100.half true true

private def pw226 := cornerPower qLo qHi (25402933/33554432:ℚ) (6433271449655,6433271449677) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (33317323/33554432:ℚ) (9888231934712,9888231934716) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (4431413/33554432:ℚ) (404099973452,404099973463) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (3957195/33554432:ℚ) (337738325343,337738325354) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw31,pw78,![pw226,pw227,pw228,pw229]⟩

private def shift_10111001 : Fin 3 → ℚ := ![(280261/65536:ℚ), (22555137/16777216:ℚ), (-1668585/1048576:ℚ)]

private def mixed_10111001 : ℚ := (-1382713/262144:ℚ)

private def form_10111001 : CornerBilinear := cornerBilinearOf 1 shift_10111001 mixed_10111001

private theorem check_10111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111001) (cross:=mixed_10111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111001) (ps:=profiles) box_10111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw120,pw101,pw32] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_1011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011100 :=
  adaptiveCornerCheck_split box_1011100 true check_10111000 check_10111001

private def box_1011101 : RayRectangle := box_101110.half true true

private def pw230 := cornerPower qLo qHi (15496543/16777216:ℚ) (8817438857258,8817438857268) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (18057889/16777216:ℚ) (11236600199996,11236600200008) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (816479/16777216:ℚ) (83042621060,83042621066) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw31,pw0,![pw230,pw231,pw232,pw232]⟩

private def pw233 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_1011101 : Fin 3 → ℚ := ![(219313/262144:ℚ), (3901047/8388608:ℚ), (-1756659/4194304:ℚ)]

private def mixed_1011101 : ℚ := (-180405/262144:ℚ)

private def form_1011101 : CornerBilinear := cornerBilinearOf 1 shift_1011101 mixed_1011101

private theorem check_1011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011101) (cross:=mixed_1011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011101) (ps:=profiles) box_1011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw233,pw136,pw60] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_split box_101110 true check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half false true

private def box_1011110 : RayRectangle := box_101111.half true false

private def box_10111100 : RayRectangle := box_1011110.half false false

private def pw234 := cornerPower qLo qHi (3175203/4194304:ℚ) (6432746037511,6432746037533) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (4164829/4194304:ℚ) (9888847695705,9888847695709) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (291619/4194304:ℚ) (146170771251,146170771258) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (756957/4194304:ℚ) (662887458235,662887458250) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw87,pw78,![pw234,pw235,pw236,pw237]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10111100 : Fin 3 → ℚ := ![(446929/524288:ℚ), (15620777/16777216:ℚ), (-971747/1048576:ℚ)]

private def mixed_10111100 : ℚ := (52009/262144:ℚ)

private def form_10111100 : CornerBilinear := cornerBilinearOf 1 shift_10111100 mixed_10111100

private theorem check_10111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111100) (cross:=mixed_10111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111100) (ps:=profiles) box_10111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt50 pt39 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw45,pw33,pw93] (by decide +kernel) (gx:=gap13Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_10111101 : RayRectangle := box_1011110.half false true

private def box_101111010 : RayRectangle := box_10111101.half true false

private def pw238 := cornerPower qLo qHi (333593/524288:ℚ) (4884137435245,4884137435272) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (518375/524288:ℚ) (9821836084508,9821836084512) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (38681/524288:ℚ) (160586109306,160586109313) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (157927/524288:ℚ) (1492982073283,1492982073305) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw87,pw200,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (10724291/16777216:ℚ) (4919947494010,4919947494036) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (16538685/16777216:ℚ) (9775595987810,9775595987814) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (238531/16777216:ℚ) (11811275141,11811275144) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (6052925/16777216:ℚ) (1987241082878,1987241082902) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw7,pw200,![pw242,pw243,pw244,pw245]⟩

private def shift_101111010 : Fin 3 → ℚ := ![(72689/262144:ℚ), (15077589/16777216:ℚ), (-1852639/2097152:ℚ)]

private def mixed_101111010 : ℚ := (65919/65536:ℚ)

private def form_101111010 : CornerBilinear := cornerBilinearOf 1 shift_101111010 mixed_101111010

private theorem check_101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111010) (cross:=mixed_101111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111010) (ps:=profiles) box_101111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt53 pt41 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw45,pw44,pw16] (by decide +kernel) (gx:=gap14Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_101111011 : RayRectangle := box_10111101.half true true

private def pw246 := cornerPower qLo qHi (25400969/33554432:ℚ) (6432483136692,6432483136714) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (33319287/33554432:ℚ) (9889155816716,9889155816720) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (235145/33554432:ℚ) (3848880011,3848880014) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (8153463/33554432:ℚ) (1062152064716,1062152064735) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw7,pw78,![pw246,pw247,pw248,pw249]⟩

private def shift_101111011 : Fin 3 → ℚ := ![(453521/1048576:ℚ), (15090569/16777216:ℚ), (-1855235/2097152:ℚ)]

private def mixed_101111011 : ℚ := (99285/131072:ℚ)

private def form_101111011 : CornerBilinear := cornerBilinearOf 1 shift_101111011 mixed_101111011

private theorem check_101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111011) (cross:=mixed_101111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111011) (ps:=profiles) box_101111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt52 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw45,pw44,pw102] (by decide +kernel) (gx:=gap14Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_10111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111101 :=
  adaptiveCornerCheck_split box_10111101 true check_101111010 check_101111011

private theorem check_1011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011110 :=
  adaptiveCornerCheck_split box_1011110 false check_10111100 check_10111101

private def box_1011111 : RayRectangle := box_101111.half true true

private def box_10111110 : RayRectangle := box_1011111.half false false

private def pw250 := cornerPower qLo qHi (32086995/33554432:ℚ) (9315768528316,9315768528323) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (35021869/33554432:ℚ) (10701965477066,10701965477074) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (629715/33554432:ℚ) (18339794676,18339794680) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw87,pw0,![pw250,pw251,pw252,pw252]⟩

private def pw253 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_10111110 : Fin 3 → ℚ := ![(4335539/1048576:ℚ), (3679667/4194304:ℚ), (-3586285/4194304:ℚ)]

private def mixed_10111110 : ℚ := (-547609/131072:ℚ)

private def form_10111110 : CornerBilinear := cornerBilinearOf 1 shift_10111110 mixed_10111110

private theorem check_10111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111110) (cross:=mixed_10111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111110) (ps:=profiles) box_10111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt52 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw253,pw33,pw66] (by decide +kernel) (gx:=gap13Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_10111111 : RayRectangle := box_1011111.half false true

private def box_101111110 : RayRectangle := box_10111111.half true false

private def pw254 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (29080249/33554432:ℚ) (7970613932855,7970613932870) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (33834311/33554432:ℚ) (10132524572362,10132524572366) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1817273/33554432:ℚ) (98381827204,98381827210) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (2377031/33554432:ℚ) (150572189491,150572189498) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw87,pw254,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (29453207/33554432:ℚ) (8133242091197,8133242091211) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (33461353/33554432:ℚ) (9956069295068,9956069295071) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (93079/33554432:ℚ) (885956220,885956223) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (4101225/33554432:ℚ) (357428108009,357428108020) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw7,pw254,![pw259,pw260,pw261,pw262]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw51.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101111110 : Fin 3 → ℚ := ![(3290909/1048576:ℚ), (15689675/16777216:ℚ), (-977543/1048576:ℚ)]

private def mixed_101111110 : ℚ := (-373613/131072:ℚ)

private def form_101111110 : CornerBilinear := cornerBilinearOf 1 shift_101111110 mixed_101111110

private theorem check_101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111110) (cross:=mixed_101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111110) (ps:=profiles) box_101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt57 pt55 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw88,pw44,pw32] (by decide +kernel) (gx:=gap14Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_101111111 : RayRectangle := box_10111111.half true true

private def pw263 := cornerPower qLo qHi (33505505/33554432:ℚ) (9976898914185,9976898914188) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (33603359/33554432:ℚ) (10023120798436,10023120798440) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (48927/33554432:ℚ) (319688701,319688704) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw263,pw264,pw265,pw265]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw221.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw221 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101111111 : Fin 3 → ℚ := ![(3997241/524288:ℚ), (15690095/16777216:ℚ), (-977573/1048576:ℚ)]

private def mixed_101111111 : ℚ := (-65347/8192:ℚ)

private def form_101111111 : CornerBilinear := cornerBilinearOf 1 shift_101111111 mixed_101111111

private theorem check_101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111111) (cross:=mixed_101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111111) (ps:=profiles) box_101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt56 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw120,pw156,pw60] (by decide +kernel) (gx:=gap14Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_10111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111111 :=
  adaptiveCornerCheck_split box_10111111 true check_101111110 check_101111111

private theorem check_1011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011111 :=
  adaptiveCornerCheck_split box_1011111 false check_10111110 check_10111111

private theorem check_101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_split box_101111 true check_1011110 check_1011111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 false check_101110 check_101111

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def pw266 := cornerPower qLo qHi (2382341/8388608:ℚ) (1359950902316,1359950902337) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (6006267/8388608:ℚ) (5889050708901,5889050708925) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (285189/8388608:ℚ) (47031845327,47031845331) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (8103419/8388608:ℚ) (9466540985626,9466540985633) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower qLo qHi (12603019/33554432:ℚ) (2118139679671,2118139679696) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (25145717/33554432:ℚ) (6330333598152,6330333598175) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (20107/33554432:ℚ) (78093104,78093107) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (29340021/33554432:ℚ) (8083759305469,8083759305484) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw31,![pw270,pw271,pw272,pw273]⟩

private def gap24Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000 : Fin 3 → ℚ := ![(419765/2097152:ℚ), (5301313/8388608:ℚ), (1779/1048576:ℚ)]

private def mixed_1100000 : ℚ := (-980061/524288:ℚ)

private def form_1100000 : CornerBilinear := cornerBilinearOf 1 shift_1100000 mixed_1100000

private theorem check_1100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000) (cross:=mixed_1100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000) (ps:=profiles) box_1100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt29 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw67,pw66,pw52] (by decide +kernel) (gx:=gap24Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1100001 : RayRectangle := box_110000.half true true

private def pw274 := cornerPower qLo qHi (3985261/8388608:ℚ) (3073884947364,3073884947392) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (6500499/8388608:ℚ) (6675382774635,6675382774656) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (209043/8388608:ℚ) (28746508857,28746508861) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw274,pw275,pw276,pw275]⟩

private def shift_1100001 : Fin 3 → ℚ := ![(852229/4194304:ℚ), (10854297/16777216:ℚ), (-248113/2097152:ℚ)]

private def mixed_1100001 : ℚ := (-124095/65536:ℚ)

private def form_1100001 : CornerBilinear := cornerBilinearOf 1 shift_1100001 mixed_1100001

private theorem check_1100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001) (cross:=mixed_1100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001) (ps:=profiles) box_1100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt33 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw61,pw60,pw221] (by decide +kernel) (gx:=gap24Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw277 := cornerPower qLo qHi (3681035/8388608:ℚ) (2710361926704,2710361926731) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (4707573/8388608:ℚ) (4002619084175,4002619084203) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (513269/8388608:ℚ) (119369641050,119369641056) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (8901877/8388608:ℚ) (10986993302869,10986993302879) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (19944915/33554432:ℚ) (4384589246618,4384589246645) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (21998125/33554432:ℚ) (5121233499485,5121233499511) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (5220909/33554432:ℚ) (524015733988,524015734001) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (30386733/33554432:ℚ) (8545592753527,8545592753539) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw281,pw282,pw283,pw284]⟩

private def shift_110001 : Fin 3 → ℚ := ![(-125059/524288:ℚ), (3110657/4194304:ℚ), (-3408281/4194304:ℚ)]

private def mixed_110001 : ℚ := (1190905/1048576:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 1 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw217,pw62,pw33,pw120] (by decide +kernel) (gx:=gap10Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def box_110010000 : RayRectangle := box_11001000.half true false

private def pw285 := cornerPower qLo qHi (2913875/8388608:ℚ) (1871350478196,1871350478220) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (7571885/8388608:ℚ) (8501421149958,8501421149970) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (292435/8388608:ℚ) (48939856176,48939856181) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (5999021/8388608:ℚ) (5877794174916,5877794174940) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw87,pw15,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (14729881/33554432:ℚ) (2712037075578,2712037075604) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (31407463/33554432:ℚ) (9005017823321,9005017823331) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (49817/33554432:ℚ) (328954575,328954578) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (20921703/33554432:ℚ) (4729774240205,4729774240232) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw87,pw166,![pw289,pw290,pw291,pw292]⟩

private def gap25Cap : ℚ := 4*(pw155.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw155 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110010000 : Fin 3 → ℚ := ![(-51311/1048576:ℚ), (12370365/16777216:ℚ), (-1006147/2097152:ℚ)]

private def mixed_110010000 : ℚ := (14459/65536:ℚ)

private def form_110010000 : CornerBilinear := cornerBilinearOf 1 shift_110010000 mixed_110010000

private theorem check_110010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010000) (cross:=mixed_110010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010000) (ps:=profiles) box_110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt40 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw52,pw44,pw63] (by decide +kernel) (gx:=gap25Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw293 := cornerPower qLo qHi (4519253/8388608:ℚ) (3751822032071,3751822032099) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (8063659/8388608:ℚ) (9393027964339,9393027964346) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (199339/8388608:ℚ) (26660369659,26660369663) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (4393643/8388608:ℚ) (3587891443092,3587891443120) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw87,pw3,![pw293,pw294,pw295,pw296]⟩

private def shift_110010001 : Fin 3 → ℚ := ![(-1269293/1048576:ℚ), (14406597/16777216:ℚ), (-1684891/2097152:ℚ)]

private def mixed_110010001 : ℚ := (13591/4096:ℚ)

private def form_110010001 : CornerBilinear := cornerBilinearOf 1 shift_110010001 mixed_110010001

private theorem check_110010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010001) (cross:=mixed_110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010001) (ps:=profiles) box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw45,pw156,pw217] (by decide +kernel) (gx:=gap25Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw297 := cornerPower qLo qHi (3224137/8388608:ℚ) (2196860389715,2196860389741) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (7261623/8388608:ℚ) (7955954101018,7955954101033) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (78409/8388608:ℚ) (6075717627,6075717630) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (6213047/8388608:ℚ) (6213613706494,6213613706517) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw31,pw15,![pw297,pw298,pw299,pw300]⟩

private def pw301 := cornerPower qLo qHi (9678125/16777216:ℚ) (4181258514118,4181258514146) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (15487699/16777216:ℚ) (8809464368470,8809464368481) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (807635/16777216:ℚ) (81621459026,81621459032) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (9196243/16777216:ℚ) (3856126756345,3856126756373) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw31,pw3,![pw301,pw302,pw303,pw304]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw156.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001001 : Fin 3 → ℚ := ![(-77141/524288:ℚ), (6373043/8388608:ℚ), (-1094509/2097152:ℚ)]

private def mixed_11001001 : ℚ := (-19095/131072:ℚ)

private def form_11001001 : CornerBilinear := cornerBilinearOf 1 shift_11001001 mixed_11001001

private theorem check_11001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001) (cross:=mixed_11001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001) (ps:=profiles) box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw52,pw156,pw51] (by decide +kernel) (gx:=gap26Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw305 := cornerPower qLo qHi (10719319/16777216:ℚ) (4916332703850,4916332703877) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (14446505/16777216:ℚ) (7889426353652,7889426353668) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (1863593/16777216:ℚ) (307157553513,307157553523) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (10252201/16777216:ℚ) (4581124650836,4581124650863) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw305,pw306,pw307,pw308]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(-477363/524288:ℚ), (7173487/8388608:ℚ), (-1613753/2097152:ℚ)]

private def mixed_1100101 : ℚ := (240527/131072:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 1 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt62 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw61,pw60,pw62] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw309 := cornerPower qLo qHi (779849/1048576:ℚ) (6254471717811,6254471717834) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (793015/1048576:ℚ) (6422656703213,6422656703235) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (268727/1048576:ℚ) (1155659056018,1155659056038) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw309,pw310,pw311,pw310]⟩

private def shift_110011 : Fin 3 → ℚ := ![(-74227/1048576:ℚ), (5412489/8388608:ℚ), (-1790631/4194304:ℚ)]

private def mixed_110011 : ℚ := (487341/1048576:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 1 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt70 pt64 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw221,pw101,pw67] (by decide +kernel) (gx:=gap10Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw312 := cornerPower qLo qHi (3844453/4194304:ℚ) (8710603403703,8710603403714) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (2447003/4194304:ℚ) (4256753603240,4256753603268) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (4544155/4194304:ℚ) (11353923612692,11353923612705) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw312,pw313,pw313,pw314]⟩

private def gap27Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1101 : Fin 3 → ℚ := ![(132463/524288:ℚ), (2080569/4194304:ℚ), (-577791/2097152:ℚ)]

private def mixed_1101 : ℚ := (58593/524288:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 1 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt71 pt14 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw62,pw125,pw35] (by decide +kernel) (gx:=gap17Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half false false

private def pw315 := cornerPower qLo qHi (25881707/33554432:ℚ) (6626503360629,6626503360650) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (32838549/33554432:ℚ) (9663964998924,9663964998930) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (1381269/33554432:ℚ) (63691199199,63691199205) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (9769877/33554432:ℚ) (1414753358347,1414753358369) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw87,pw78,![pw315,pw316,pw317,pw318]⟩

private def shift_11100000 : Fin 3 → ℚ := ![(275389/1048576:ℚ), (15082781/16777216:ℚ), (-1853937/2097152:ℚ)]

private def mixed_11100000 : ℚ := (97483/262144:ℚ)

private def form_11100000 : CornerBilinear := cornerBilinearOf 1 shift_11100000 mixed_11100000

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100000) (cross:=mixed_11100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100000) (ps:=profiles) box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt55 pt67 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw45,pw156,pw119] (by decide +kernel) (gx:=gap25Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11100001 : RayRectangle := box_1110000.half false true

private def pw319 := cornerPower qLo qHi (25969241/33554432:ℚ) (6662059652405,6662059652427) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (32751015/33554432:ℚ) (9623167991511,9623167991517) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (3390887/33554432:ℚ) (264405422735,264405422744) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (11779495/33554432:ℚ) (1903002002278,1903002002302) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw31,pw78,![pw319,pw320,pw321,pw322]⟩

private def shift_11100001 : Fin 3 → ℚ := ![(-1307035/524288:ℚ), (1123265/1048576:ℚ), (-4802095/4194304:ℚ)]

private def mixed_11100001 : ℚ := (148963/32768:ℚ)

private def form_11100001 : CornerBilinear := cornerBilinearOf 1 shift_11100001 mixed_11100001

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100001) (cross:=mixed_11100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100001) (ps:=profiles) box_11100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt73 pt69 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw45,pw60,pw36] (by decide +kernel) (gx:=gap26Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 false check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw323 := cornerPower qLo qHi (26591731/33554432:ℚ) (6916933245405,6916933245425) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (32128525/33554432:ℚ) (9334886196061,9334886196069) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (6962701/33554432:ℚ) (827017614456,827017614473) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (15351309/33554432:ℚ) (2895607128713,2895607128740) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw15,pw78,![pw323,pw324,pw325,pw326]⟩

private def shift_1110001 : Fin 3 → ℚ := ![(-363129/262144:ℚ), (3912283/4194304:ℚ), (-3878585/4194304:ℚ)]

private def mixed_1110001 : ℚ := (729949/262144:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt74 pt70 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw45,pw136,pw217] (by decide +kernel) (gx:=gap9Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half false false

private def pw327 := cornerPower qLo qHi (33506109/33554432:ℚ) (9977183975067,9977183975070) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (33602755/33554432:ℚ) (10022835253857,10022835253860) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (2145475/33554432:ℚ) (127995849141,127995849148) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw87,pw0,![pw327,pw328,pw329,pw329]⟩

private def shift_11100100 : Fin 3 → ℚ := ![(-218141/262144:ℚ), (15689855/16777216:ℚ), (-488779/524288:ℚ)]

private def mixed_11100100 : ℚ := (240067/131072:ℚ)

private def form_11100100 : CornerBilinear := cornerBilinearOf 1 shift_11100100 mixed_11100100

private theorem check_11100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100100) (cross:=mixed_11100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100100) (ps:=profiles) box_11100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt59 pt73 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw88,pw44,pw145] (by decide +kernel) (gx:=gap25Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11100101 : RayRectangle := box_1110010.half false true

private def pw330 := cornerPower qLo qHi (33507317/33554432:ℚ) (9977754105848,9977754105851) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (33601547/33554432:ℚ) (10022264173706,10022264173709) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (4241419/33554432:ℚ) (376986086145,376986086156) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw31,pw0,![pw330,pw331,pw332,pw332]⟩

private def shift_11100101 : Fin 3 → ℚ := ![(43879/65536:ℚ), (14115227/16777216:ℚ), (-439553/524288:ℚ)]

private def mixed_11100101 : ℚ := (43163/131072:ℚ)

private def form_11100101 : CornerBilinear := cornerBilinearOf 1 shift_11100101 mixed_11100101

private theorem check_11100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100101) (cross:=mixed_11100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100101) (ps:=profiles) box_11100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt76 pt74 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw88,pw33,pw102] (by decide +kernel) (gx:=gap26Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_split box_1110010 false check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw333 := cornerPower qLo qHi (16893629/16777216:ℚ) (10110199651961,10110199651964) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (16660803/16777216:ℚ) (9890246734700,9890246734704) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (4077891/16777216:ℚ) (1062630915781,1062630915800) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw333,pw334,pw335,pw335]⟩

private def shift_1110011 : Fin 3 → ℚ := ![(447015/2097152:ℚ), (3768085/4194304:ℚ), (-3686321/4194304:ℚ)]

private def mixed_1110011 : ℚ := (342549/524288:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 1 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt77 pt75 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw88,pw32,pw114] (by decide +kernel) (gx:=gap9Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw336 := cornerPower qLo qHi (7464215/8388608:ℚ) (8310617075860,8310617075874) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (7215849/8388608:ℚ) (7876613718148,7876613718163) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (3021545/8388608:ℚ) (1982125770817,1982125770841) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (5118697/8388608:ℚ) (4570642327951,4570642327978) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw3,pw78,![pw336,pw337,pw338,pw339]⟩

private def shift_111010 : Fin 3 → ℚ := ![(43743/1048576:ℚ), (302003/524288:ℚ), (-605095/2097152:ℚ)]

private def mixed_111010 : ℚ := (251401/1048576:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 1 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt75 pt71 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw52,pw102,pw62] (by decide +kernel) (gx:=gap10Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def pw340 := cornerPower qLo qHi (28251111/33554432:ℚ) (7613433189194,7613433189211) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (30469145/33554432:ℚ) (8582355831212,8582355831224) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (9497625/33554432:ℚ) (1352778773634,1352778773656) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (17886233/33554432:ℚ) (3689258603798,3689258603825) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw166,pw78,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (8596051/8388608:ℚ) (10394772745240,10394772745246) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (8181165/8388608:ℚ) (9610897185917,9610897185923) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (2938285/8388608:ℚ) (1896258116475,1896258116500) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw166,pw0,![pw344,pw345,pw346,pw346]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(-1374765/1048576:ℚ), (10732715/8388608:ℚ), (-5126091/4194304:ℚ)]

private def mixed_1110110 : ℚ := (531217/262144:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 1 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt78 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw45,pw102,pw36] (by decide +kernel) (gx:=gap15Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half false true

private def pw347 := cornerPower qLo qHi (4357243/4194304:ℚ) (10622680105278,10622680105285) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (4031365/4194304:ℚ) (9391312848204,9391312848211) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (1934213/4194304:ℚ) (2932283583357,2932283583384) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw347,pw348,pw349,pw349]⟩

private def shift_1110111 : Fin 3 → ℚ := ![(-181539/131072:ℚ), (2741339/2097152:ℚ), (-166713/131072:ℚ)]

private def mixed_1110111 : ℚ := (1132009/524288:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 1 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt81 pt79 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw45,pw114,pw217] (by decide +kernel) (gx:=gap16Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def pw350 := cornerPower qLo qHi (2523427/2097152:ℚ) (13408151628179,13408151628208) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1670877/2097152:ℚ) (6975692006128,6975692006147) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw350,pw351,pw351,pw351]⟩

private def shift_1111 : Fin 3 → ℚ := ![(288073/1048576:ℚ), (488053/1048576:ℚ), (-224717/1048576:ℚ)]

private def mixed_1111 : ℚ := (17723/262144:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 1 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt82 pt72 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw52,pw34,pw253] (by decide +kernel) (gx:=gap17Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)], ![(309/800:ℚ), (309/800:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(317/800:ℚ), (317/800:ℚ), (79/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (133/400:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (141/400:ℚ), (79/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(314103327/1000000000:ℚ), (38695839/125000000:ℚ), (376329961/1000000000:ℚ)], ![(62324121/200000000:ℚ), (309353847/1000000000:ℚ), (94756387/250000000:ℚ)], ![(232671309/1000000000:ℚ), (77480999/200000000:ℚ), (23745231/62500000:ℚ)], ![(118511039/500000000:ℚ), (47721421/125000000:ℚ), (190603277/500000000:ℚ)], ![(3449207/15625000:ℚ), (49174327/125000000:ℚ), (48232017/125000000:ℚ)], ![(205458353/1000000000:ℚ), (198839289/500000000:ℚ), (396863069/1000000000:ℚ)], ![(288625631/1000000000:ℚ), (70726397/250000000:ℚ), (428468781/1000000000:ℚ)], ![(281464849/1000000000:ℚ), (282196833/1000000000:ℚ), (218169159/500000000:ℚ)], ![(111195039/500000000:ℚ), (69365723/200000000:ℚ), (430781307/1000000000:ℚ)], ![(102830287/500000000:ℚ), (356727639/1000000000:ℚ), (437611787/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip011Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip101Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)],![(288852007/1000000000:ℚ), (57178829/200000000:ℚ), (53156731/125000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)],![(282670777/1000000000:ℚ), (140456561/500000000:ℚ), (436416101/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)],![(2232653/12500000:ℚ), (390624873/1000000000:ℚ), (430762887/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)],![(161179587/1000000000:ℚ), (402453559/1000000000:ℚ), (218183427/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (1/4:ℚ), (1/4:ℚ), (3/100:ℚ)],![(138354603/500000000:ℚ), (274545119/1000000000:ℚ), (17949827/40000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (13/50:ℚ), (13/50:ℚ), (1/100:ℚ)],![(267683731/1000000000:ℚ), (66653157/250000000:ℚ), (465703641/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)],![(5634237/31250000:ℚ), (91896553/250000000:ℚ), (113029551/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)],![(161179587/1000000000:ℚ), (1490411/4000000:ℚ), (466217663/1000000000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (9217843/33554432:ℚ) (1290163986320,1290163986341) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (24336589/33554432:ℚ) (6010537199383,6010537199406) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (42772275/33554432:ℚ) (14691792783558,14691792783599) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (4312491/33554432:ℚ) (387047292878,387047292889) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (29241941/33554432:ℚ) (8040970774556,8040970774571) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (37866923/33554432:ℚ) (12112298883237,12112298883255) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (18494105/33554432:ℚ) (3889949238803,3889949238831) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (15060327/33554432:ℚ) (2809098675839,2809098675866) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw10]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_00 : Fin 3 → ℚ := ![(3750477/8388608:ℚ), (1297801/8388608:ℚ), (-1716889/16777216:ℚ)]

private def mixed_00 : ℚ := (-4788029/16777216:ℚ)

private def form_00 : CornerBilinear := cornerBilinearOf 2 shift_00 mixed_00

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00) (cross:=mixed_00)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00) (ps:=profiles) box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half true false

private def pw17 := cornerPower qLo qHi (2052345/4194304:ℚ) (3221161680844,3221161680871) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (4239111/4194304:ℚ) (10169846972798,10169846972802) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (4149497/4194304:ℚ) (9831211114175,9831211114179) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (6477129/8388608:ℚ) (6637385709576,6637385709598) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (6105783/8388608:ℚ) (6044449383951,6044449383975) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1911479/8388608:ℚ) (959282013251,959282013269) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (2282825/8388608:ℚ) (1271018307308,1271018307328) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(3750477/8388608:ℚ), (974197/8388608:ℚ), (-1716889/16777216:ℚ)]

private def mixed_010 : ℚ := (-106747/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 2 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw26,pw27,pw28] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw29 := cornerPower qLo qHi (22104573/33554432:ℚ) (5160566694372,5160566694398) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (45004291/33554432:ℚ) (15925354565836,15925354565889) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw29,pw30,pw29,pw29]⟩

private def pw31 := cornerPower qLo qHi (5036533/8388608:ℚ) (4454905902870,4454905902897) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (7546379/8388608:ℚ) (8456077071591,8456077071604) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (842229/8388608:ℚ) (261695223000,261695223010) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (25610089/33554432:ℚ) (6516619985301,6516619985322) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (41498775/33554432:ℚ) (14004540866104,14004540866139) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (8832873/33554432:ℚ) (1205812568279,1205812568299) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw34,pw35,pw36,pw36]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw27.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(1109845/2097152:ℚ), (3146507/8388608:ℚ), (-1854187/16777216:ℚ)]

private def mixed_0110 : ℚ := (6933/131072:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 2 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw37,pw38,pw39] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw40 := cornerPower qLo qHi (5983999/8388608:ℚ) (5854483092541,5854483092565) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (6598913/8388608:ℚ) (6836269487338,6836269487359) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (307457/8388608:ℚ) (52983861172,52983861177) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3886847/8388608:ℚ) (2954445530783,2954445530810) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw24,pw12,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (28029867/33554432:ℚ) (7519149076453,7519149076470) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (39078997/33554432:ℚ) (12732516341533,12732516341556) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (2864043/33554432:ℚ) (202320114179,202320114187) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw44,pw45,pw46,pw46]⟩

private def pw47 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw48.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_01110 : Fin 3 → ℚ := ![(-482823/2097152:ℚ), (5664823/8388608:ℚ), (-8224859/16777216:ℚ)]

private def mixed_01110 : ℚ := (685043/1048576:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 2 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw50,pw51,pw52] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half true false

private def pw53 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (25673899/33554432:ℚ) (6542373428998,6542373429020) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (33046357/33554432:ℚ) (9761073001879,9761073001883) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (508075/33554432:ℚ) (13051194674,13051194677) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (8896683/33554432:ℚ) (1219648273754,1219648273774) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw24,pw53,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (14745773/16777216:ℚ) (8150028437018,8150028437032) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (14614355/16777216:ℚ) (8035205015802,8035205015817) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (2031443/16777216:ℚ) (352146766234,352146766245) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (2162861/16777216:ℚ) (388931101882,388931101893) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw53,![pw58,pw59,pw60,pw61]⟩

private def gap5Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw27.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_011110 : Fin 3 → ℚ := ![(2956019/2097152:ℚ), (305637/2097152:ℚ), (-245655/2097152:ℚ)]

private def mixed_011110 : ℚ := (-1845127/1048576:ℚ)

private def form_011110 : CornerBilinear := cornerBilinearOf 2 shift_011110 mixed_011110

private theorem check_011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011110) (cross:=mixed_011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011110) (ps:=profiles) box_011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw39,pw48,pw63] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_011111 : RayRectangle := box_01111.half true true

private def pw64 := cornerPower qLo qHi (2017751/2097152:ℚ) (9406592343639,9406592343646) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (2176553/2097152:ℚ) (10606699022549,10606699022556) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (79401/2097152:ℚ) (55781999405,55781999410) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw64,pw65,pw66,pw66]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def shift_011111 : Fin 3 → ℚ := ![(1686163/4194304:ℚ), (700917/2097152:ℚ), (-542115/2097152:ℚ)]

private def mixed_011111 : ℚ := (-218251/524288:ℚ)

private def form_011111 : CornerBilinear := cornerBilinearOf 2 shift_011111 mixed_011111

private theorem check_011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011111) (cross:=mixed_011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011111) (ps:=profiles) box_011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw69,pw51] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_split box_01111 true check_011110 check_011111

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def pw70 := cornerPower qLo qHi (7110107/33554432:ℚ) (854939470564,854939470581) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (43221541/33554432:ℚ) (14937131012227,14937131012270) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (23887323/33554432:ℚ) (5835625523221,5835625523246) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw70,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (11628039/16777216:ℚ) (5593101564025,5593101564049) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (5149177/16777216:ℚ) (1537951525542,1537951525564) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (13537785/16777216:ℚ) (7117466386205,7117466386224) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3239431/16777216:ℚ) (737800069944,737800069960) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(3626635/8388608:ℚ), (1297801/8388608:ℚ), (-1716889/16777216:ℚ)]

private def mixed_100 : ℚ := (-1964357/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw63,pw78,pw79] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half false true

private def pw80 := cornerPower qLo qHi (10746683/33554432:ℚ) (1645413094848,1645413094871) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (56362181/33554432:ℚ) (22750640252980,22750640253108) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw80,pw80,pw81,pw80]⟩

private def pw82 := cornerPower qLo qHi (28192935/33554432:ℚ) (7588599220281,7588599220298) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (5361497/33554432:ℚ) (546556049148,546556049162) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (38915929/33554432:ℚ) (12648410163041,12648410163064) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw82,pw83,pw84,pw83]⟩

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/27:ℚ) (8047950734647,8047950734695) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(3451751/8388608:ℚ), (965763/8388608:ℚ), (-1542005/16777216:ℚ)]

private def mixed_101 : ℚ := (-1300281/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 2 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw85,pw86,pw77] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def pw87 := cornerPower qLo qHi (20948021/33554432:ℚ) (4739207786427,4739207786454) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (12606411/33554432:ℚ) (2119043306309,2119043306334) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (20995019/33554432:ℚ) (4756071216624,4756071216651) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (12559413/33554432:ℚ) (2106535743838,2106535743863) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (14152235/16777216:ℚ) (7636237212040,7636237212057) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (11013589/16777216:ℚ) (5131957740964,5131957740990) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (6819285/16777216:ℚ) (2400544107362,2400544107388) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (1569323/16777216:ℚ) (233916905810,233916905819) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw24,pw12,![pw91,pw92,pw93,pw94]⟩

private def gap8Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(435097/1048576:ℚ), (974197/8388608:ℚ), (-1716889/16777216:ℚ)]

private def mixed_11000 : ℚ := (28981/1048576:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 2 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt5 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw14,pw95,pw13] (by decide +kernel) (gx:=gap8Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def pw96 := cornerPower qLo qHi (11853155/16777216:ℚ) (5765692217853,5765692217877) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (9118365/16777216:ℚ) (3804497442452,3804497442479) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (3464547/16777216:ℚ) (820699728192,820699728209) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw24,pw24,![pw96,pw97,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (26582007/33554432:ℚ) (6912924721638,6912924721658) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (15361033/33554432:ℚ) (2898514755165,2898514755192) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (23749641/33554432:ℚ) (5782404557553,5782404557577) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1416183/33554432:ℚ) (66261640154,66261640159) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw12,pw24,![pw99,pw100,pw101,pw102]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw48.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_110010 : Fin 3 → ℚ := ![(1886247/4194304:ℚ), (2003655/4194304:ℚ), (-465687/4194304:ℚ)]

private def mixed_110010 : ℚ := (-70955/131072:ℚ)

private def form_110010 : CornerBilinear := cornerBilinearOf 2 shift_110010 mixed_110010

private theorem check_110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010) (cross:=mixed_110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010) (ps:=profiles) box_110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt15 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw13,pw103,pw104] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_110011 : RayRectangle := box_11001.half true true

private def pw105 := cornerPower qLo qHi (30043031/33554432:ℚ) (8392900206529,8392900206542) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (20288617/33554432:ℚ) (4504947547545,4504947547573) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (3511401/33554432:ℚ) (279453568895,279453568905) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw105,pw106,pw106,pw107]⟩

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_110011 : Fin 3 → ℚ := ![(181471/4194304:ℚ), (-12039/32768:ℚ), (1681899/16777216:ℚ)]

private def mixed_110011 : ℚ := (71071/65536:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 2 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt19 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw38,pw77,pw108] (by decide +kernel) (gx:=gap9Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def pw109 := cornerPower qLo qHi (13703895/16777216:ℚ) (7256380301494,7256380301512) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (11461929/16777216:ℚ) (5466994616498,5466994616523) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (5170473/16777216:ℚ) (1548045136962,1548045136985) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (3218135/16777216:ℚ) (730127331869,730127331885) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw47,pw12,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (7671687/8388608:ℚ) (8679705717209,8679705717220) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (7008377/8388608:ℚ) (7520697193625,7520697193643) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1765497/8388608:ℚ) (845787101938,845787101955) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (331655/8388608:ℚ) (59743725375,59743725380) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw47,pw53,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap10Cap : ℚ := 4*(pw117.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw117 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw119 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_1101000 : Fin 3 → ℚ := ![(-5133/1048576:ℚ), (305637/2097152:ℚ), (-245655/2097152:ℚ)]

private def mixed_1101000 : ℚ := (38009/65536:ℚ)

private def form_1101000 : CornerBilinear := cornerBilinearOf 2 shift_1101000 mixed_1101000

private theorem check_1101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101000) (cross:=mixed_1101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101000) (ps:=profiles) box_1101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt12 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw15,pw119,pw51] (by decide +kernel) (gx:=gap10Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw120 := cornerPower qLo qHi (31827887/33554432:ℚ) (9196819374105,9196819374113) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (26892369/33554432:ℚ) (7041287693647,7041287693666) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (10115153/33554432:ℚ) (1494814471623,1494814471645) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1726545/33554432:ℚ) (90711368142,90711368148) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw24,pw53,![pw120,pw121,pw122,pw123]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw69.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1101001 : Fin 3 → ℚ := ![(844695/1048576:ℚ), (1159805/4194304:ℚ), (-3579/16384:ℚ)]

private def mixed_1101001 : ℚ := (-244459/524288:ℚ)

private def form_1101001 : CornerBilinear := cornerBilinearOf 2 shift_1101001 mixed_1101001

private theorem check_1101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101001) (cross:=mixed_1101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101001) (ps:=profiles) box_1101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt19 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw49,pw124,pw108] (by decide +kernel) (gx:=gap11Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def box_11010100 : RayRectangle := box_1101010.half false false

private def pw125 := cornerPower qLo qHi (30107351/33554432:ℚ) (8421397598915,8421397598928) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (28612905/33554432:ℚ) (7768545463833,7768545463849) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (5544233/33554432:ℚ) (576374128165,576374128179) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (2844375/33554432:ℚ) (200122432869,200122432878) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw117,pw53,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (4138249/4194304:ℚ) (9789006369179,9789006369183) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (4250359/4194304:ℚ) (10212649628478,10212649628482) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (318199/4194304:ℚ) (167843166212,167843166220) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw117,pw0,![pw129,pw130,pw131,pw131]⟩

private def pw132 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw132.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw132 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_11010100 : Fin 3 → ℚ := ![(262821/262144:ℚ), (700917/2097152:ℚ), (-542115/2097152:ℚ)]

private def mixed_11010100 : ℚ := (-206171/262144:ℚ)

private def form_11010100 : CornerBilinear := cornerBilinearOf 2 shift_11010100 mixed_11010100

private theorem check_11010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010100) (cross:=mixed_11010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010100) (ps:=profiles) box_11010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw133,pw134,pw135] (by decide +kernel) (gx:=gap12Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_11010101 : RayRectangle := box_1101010.half false true

private def pt28 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw0,pw0,pw47,pw47]⟩

private def pw136 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw136.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010101 : Fin 3 → ℚ := ![(19077/262144:ℚ), (532353/2097152:ℚ), (-420243/2097152:ℚ)]

private def mixed_11010101 : ℚ := (130957/262144:ℚ)

private def form_11010101 : CornerBilinear := cornerBilinearOf 2 shift_11010101 mixed_11010101

private theorem check_11010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010101) (cross:=mixed_11010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010101) (ps:=profiles) box_11010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt24 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw26,pw108,pw69] (by decide +kernel) (gx:=gap13Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101010 :=
  adaptiveCornerCheck_split box_1101010 false check_11010100 check_11010101

private def box_1101011 : RayRectangle := box_110101.half false true

private def box_11010110 : RayRectangle := box_1101011.half true false

private def pw137 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (16163129/16777216:ℚ) (9426107605110,9426107605116) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (15294151/16777216:ℚ) (8635613359111,8635613359122) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2711239/16777216:ℚ) (556441631553,556441631566) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (614087/16777216:ℚ) (52870964062,52870964067) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw47,pw137,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (33367895/33554432:ℚ) (9912031574813,9912031574817) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (29546665/33554432:ℚ) (8174184112279,8174184112293) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (8575145/33554432:ℚ) (1150525832467,1150525832486) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (4380841/33554432:ℚ) (396815110632,396815110643) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw24,pw137,![pw142,pw143,pw144,pw145]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw14.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010110 : Fin 3 → ℚ := ![(359001/2097152:ℚ), (89535/524288:ℚ), (-2334321/16777216:ℚ)]

private def mixed_11010110 : ℚ := (49751/131072:ℚ)

private def form_11010110 : CornerBilinear := cornerBilinearOf 2 shift_11010110 mixed_11010110

private theorem check_11010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010110) (cross:=mixed_11010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010110) (ps:=profiles) box_11010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt29 pt25 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw118,pw119,pw135] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11010111 : RayRectangle := box_1101011.half true true

private def pt31 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw0,pw0,pw24,pw24]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw15.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010111 : Fin 3 → ℚ := ![(-779493/262144:ℚ), (-172659/2097152:ℚ), (172659/2097152:ℚ)]

private def mixed_11010111 : ℚ := (1041637/262144:ℚ)

private def form_11010111 : CornerBilinear := cornerBilinearOf 2 shift_11010111 mixed_11010111

private theorem check_11010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010111) (cross:=mixed_11010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010111) (ps:=profiles) box_11010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw39,pw51,pw48] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101011 :=
  adaptiveCornerCheck_split box_1101011 true check_11010110 check_11010111

private theorem check_110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def pw146 := cornerPower qLo qHi (518483/524288:ℚ) (9825079613942,9825079613946) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (399021/524288:ℚ) (6487306169844,6487306169866) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (267949/524288:ℚ) (3451081813682,3451081813710) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (136877/524288:ℚ) (1190110698375,1190110698395) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw12,pw53,![pw146,pw147,pw148,pw149]⟩

private def shift_110110 : Fin 3 → ℚ := ![(1688671/4194304:ℚ), (287351/4194304:ℚ), (-1974787/16777216:ℚ)]

private def mixed_110110 : ℚ := (23971/65536:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 2 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt25 pt22 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw103,pw52,pw51] (by decide +kernel) (gx:=gap9Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half true false

private def box_11011100 : RayRectangle := box_1101110.half false false

private def pw150 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (32787995/33554432:ℚ) (9640395504283,9640395504288) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (25932261/33554432:ℚ) (6647029817658,6647029817679) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (13349349/33554432:ℚ) (2320361605331,2320361605357) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (4960741/33554432:ℚ) (483235510170,483235510183) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw150,pw53,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (4186999/4194304:ℚ) (9972409601821,9972409601824) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (3677321/4194304:ℚ) (8118086739839,8118086739853) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1580169/4194304:ℚ) (2128359842649,2128359842674) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1055881/4194304:ℚ) (1123404735981,1123404736000) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw150,pw137,![pw155,pw156,pw157,pw158]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw48.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_11011100 : Fin 3 → ℚ := ![(-1927511/1048576:ℚ), (-553439/1048576:ℚ), (6093725/16777216:ℚ)]

private def mixed_11011100 : ℚ := (832011/262144:ℚ)

private def form_11011100 : CornerBilinear := cornerBilinearOf 2 shift_11011100 mixed_11011100

private theorem check_11011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011100) (cross:=mixed_11011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011100) (ps:=profiles) box_11011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt30 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw62,pw159,pw51] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11011101 : RayRectangle := box_1101110.half false true

private def pw160 := cornerPower qLo qHi (33543999/33554432:ℚ) (9995072361849,9995072361852) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (29370561/33554432:ℚ) (8097099837710,8097099837724) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (16787649/33554432:ℚ) (3336619321717,3336619321745) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (12593345/33554432:ℚ) (2115563313688,2115563313714) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw12,pw137,![pw160,pw161,pw162,pw163]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw104.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_11011101 : Fin 3 → ℚ := ![(-379225/2097152:ℚ), (348425/2097152:ℚ), (-2166833/8388608:ℚ)]

private def mixed_11011101 : ℚ := (173455/131072:ℚ)

private def form_11011101 : CornerBilinear := cornerBilinearOf 2 shift_11011101 mixed_11011101

private theorem check_11011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011101) (cross:=mixed_11011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011101) (ps:=profiles) box_11011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw62,pw164,pw159] (by decide +kernel) (gx:=gap17Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_split box_1101110 false check_11011100 check_11011101

private def box_1101111 : RayRectangle := box_110111.half true true

private def pw165 := cornerPower qLo qHi (33871649/33554432:ℚ) (10150253011645,10150253011649) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (33237215/33554432:ℚ) (9850575621001,9850575621005) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (16459999/33554432:ℚ) (3233994382641,3233994382668) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw165,pw166,pw167,pw167]⟩

private def shift_1101111 : Fin 3 → ℚ := ![(5005991/4194304:ℚ), (128233/131072:ℚ), (-16096607/16777216:ℚ)]

private def mixed_1101111 : ℚ := (-141113/524288:ℚ)

private def form_1101111 : CornerBilinear := cornerBilinearOf 2 shift_1101111 mixed_1101111

private theorem check_1101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111) (cross:=mixed_1101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111) (ps:=profiles) box_1101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw39,pw164,pw27] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 true check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def pw168 := cornerPower qLo qHi (31726485/33554432:ℚ) (9150422330777,9150422330785) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (10216555/33554432:ℚ) (1518634929614,1518634929636) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (35382379/33554432:ℚ) (10877096980437,10877096980446) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw168,pw169,pw170,pw169]⟩

private def shift_11100 : Fin 3 → ℚ := ![(3451751/8388608:ℚ), (268999/1048576:ℚ), (-1542005/16777216:ℚ)]

private def mixed_11100 : ℚ := (-207621/2097152:ℚ)

private def form_11100 : CornerBilinear := cornerBilinearOf 2 shift_11100 mixed_11100

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100) (cross:=mixed_11100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100) (ps:=profiles) box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt21 pt17 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw63,pw68,pw119] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def pw171 := cornerPower qLo qHi (14807297/16777216:ℚ) (8203989995820,8203989995833) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (6164223/16777216:ℚ) (2045466836478,2045466836503) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (14552831/16777216:ℚ) (7981656741789,7981656741804) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1969919/16777216:ℚ) (335393401700,335393401711) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw53,pw24,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (32548281/33554432:ℚ) (9528924535703,9528924535709) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (17783367/33554432:ℚ) (3655686439881,3655686439909) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (26171975/33554432:ℚ) (6744679478237,6744679478258) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (9394759/33554432:ℚ) (1329630287328,1329630287349) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw53,pw12,![pw175,pw176,pw177,pw178]⟩

private def shift_111010 : Fin 3 → ℚ := ![(158595/1048576:ℚ), (-160697/2097152:ℚ), (776081/16777216:ℚ)]

private def mixed_111010 : ℚ := (527337/1048576:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 2 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw52,pw15,pw51] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half false true

private def pw179 := cornerPower qLo qHi (8343739/8388608:ℚ) (9915356224931,9915356224934) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (4239173/8388608:ℚ) (3390027574349,3390027574376) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (8433477/8388608:ℚ) (10084909028250,10084909028253) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw179,pw180,pw181,pw180]⟩

private def shift_111011 : Fin 3 → ℚ := ![(797197/4194304:ℚ), (-2595031/4194304:ℚ), (143815/8388608:ℚ)]

private def mixed_111011 : ℚ := (40163/32768:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 2 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt37 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw164,pw133,pw164] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw182 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (996089/1048576:ℚ) (9218335967698,9218335967706) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (707847/1048576:ℚ) (5364255799402,5364255799428) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (576775/1048576:ℚ) (3877520121638,3877520121666) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (183559/1048576:ℚ) (631628874776,631628874790) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw12,pw182,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (33200797/33554432:ℚ) (9833474174599,9833474174603) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (21325155/33554432:ℚ) (4875149467060,4875149467087) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (25519459/33554432:ℚ) (6480106582142,6480106582164) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (12936547/33554432:ℚ) (2207669519288,2207669519314) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw53,pw182,![pw187,pw188,pw189,pw190]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw27.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111000 : Fin 3 → ℚ := ![(-1514075/2097152:ℚ), (-2093267/2097152:ℚ), (8506361/16777216:ℚ)]

private def mixed_1111000 : ℚ := (1179301/524288:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 2 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt41 pt39 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw38,pw25,pw159] (by decide +kernel) (gx:=gap6Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw191 := cornerPower qLo qHi (33395553/33554432:ℚ) (9925056609618,9925056609621) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (25324703/33554432:ℚ) (6401898972134,6401898972157) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16936095/33554432:ℚ) (3383503322556,3383503322584) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw53,pw53,![pw191,pw192,pw192,pw193]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw52.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111001 : Fin 3 → ℚ := ![(-2698185/4194304:ℚ), (-179691/262144:ℚ), (2613833/8388608:ℚ)]

private def mixed_1111001 : ℚ := (278327/131072:ℚ)

private def form_1111001 : CornerBilinear := cornerBilinearOf 2 shift_1111001 mixed_1111001

private theorem check_1111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111001) (cross:=mixed_1111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111001) (ps:=profiles) box_1111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt32 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw25,pw25,pw164] (by decide +kernel) (gx:=gap6Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw194 := cornerPower qLo qHi (17126929/16777216:ℚ) (10332386237386,10332386237391) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (12233199/16777216:ℚ) (6061429710425,6061429710448) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (16427503/16777216:ℚ) (9671642231513,9671642231519) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw53,![pw194,pw195,pw196,pw195]⟩

private def shift_111101 : Fin 3 → ℚ := ![(3430889/4194304:ℚ), (1720961/2097152:ℚ), (-2946569/4194304:ℚ)]

private def mixed_111101 : ℚ := (-15815/524288:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 2 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt43 pt40 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw25,pw26,pw14] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw197 := cornerPower qLo qHi (16644453/16777216:ℚ) (9874867906080,9874867906084) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (12715675/16777216:ℚ) (6444681492674,6444681492696) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (10618523/16777216:ℚ) (4843262767905,4843262767932) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (6424219/16777216:ℚ) (2183885341795,2183885341821) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw182,pw53,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (8495381/8388608:ℚ) (10202489030815,10202489030819) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (8281835/8388608:ℚ) (9799013050868,9799013050872) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (5136107/8388608:ℚ) (4595306537281,4595306537308) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw182,pw0,![pw201,pw202,pw203,pw203]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(2002801/2097152:ℚ), (3521091/4194304:ℚ), (-13962081/16777216:ℚ)]

private def mixed_1111100 : ℚ := (-3881/524288:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt36 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw39,pw95,pw52] (by decide +kernel) (gx:=gap18Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw204 := cornerPower qLo qHi (34561495/33554432:ℚ) (10479850437138,10479850437144) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (32547369/33554432:ℚ) (9528501354761,9528501354767) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (24158761/33554432:ℚ) (5941075945070,5941075945094) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw53,pw0,![pw204,pw205,pw206,pw206]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(3410477/2097152:ℚ), (2934153/2097152:ℚ), (-21000461/16777216:ℚ)]

private def mixed_1111101 : ℚ := (-118331/131072:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt43 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw39,pw25,pw14] (by decide +kernel) (gx:=gap19Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw207 := cornerPower qLo qHi (33743429/33554432:ℚ) (10089420754422,10089420754425) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (29171131/33554432:ℚ) (8010131221748,8010131221763) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (24976827/33554432:ℚ) (6263077646559,6263077646581) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (20782523/33554432:ℚ) (4680001381184,4680001381211) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw53,pw137,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (35327691/33554432:ℚ) (10850462723413,10850462723422) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (27586869/33554432:ℚ) (7331670437674,7331670437692) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (31781173/33554432:ℚ) (9175434367583,9175434367591) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw137,![pw211,pw212,pw213,pw212]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(7691741/4194304:ℚ), (3927147/2097152:ℚ), (-781981/524288:ℚ)]

private def mixed_1111110 : ℚ := (-725957/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 2 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt48 pt44 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw15,pw39,pw49] (by decide +kernel) (gx:=gap7Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def pw214 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw214,pw215,pw215,pw215]⟩

private def pw216 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_1111111 : Fin 3 → ℚ := ![(4253603/2097152:ℚ), (1903221/1048576:ℚ), (-24178457/16777216:ℚ)]

private def mixed_1111111 : ℚ := (-210613/131072:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 2 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt47 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw39,pw67,pw62] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (1/4:ℚ), (1/4:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (13/50:ℚ), (13/50:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(288852007/1000000000:ℚ), (57178829/200000000:ℚ), (53156731/125000000:ℚ)], ![(282670777/1000000000:ℚ), (140456561/500000000:ℚ), (436416101/1000000000:ℚ)], ![(2232653/12500000:ℚ), (390624873/1000000000:ℚ), (430762887/1000000000:ℚ)], ![(161179587/1000000000:ℚ), (402453559/1000000000:ℚ), (218183427/500000000:ℚ)], ![(138354603/500000000:ℚ), (274545119/1000000000:ℚ), (17949827/40000000:ℚ)], ![(267683731/1000000000:ℚ), (66653157/250000000:ℚ), (465703641/1000000000:ℚ)], ![(5634237/31250000:ℚ), (91896553/250000000:ℚ), (113029551/250000000:ℚ)], ![(161179587/1000000000:ℚ), (1490411/4000000:ℚ), (466217663/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip101Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)], ![(309/800:ℚ), (309/800:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(317/800:ℚ), (317/800:ℚ), (79/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (133/400:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (141/400:ℚ), (79/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(314103327/1000000000:ℚ), (38695839/125000000:ℚ), (376329961/1000000000:ℚ)], ![(62324121/200000000:ℚ), (309353847/1000000000:ℚ), (94756387/250000000:ℚ)], ![(232671309/1000000000:ℚ), (77480999/200000000:ℚ), (23745231/62500000:ℚ)], ![(118511039/500000000:ℚ), (47721421/125000000:ℚ), (190603277/500000000:ℚ)], ![(3449207/15625000:ℚ), (49174327/125000000:ℚ), (48232017/125000000:ℚ)], ![(205458353/1000000000:ℚ), (198839289/500000000:ℚ), (396863069/1000000000:ℚ)], ![(288625631/1000000000:ℚ), (70726397/250000000:ℚ), (428468781/1000000000:ℚ)], ![(281464849/1000000000:ℚ), (282196833/1000000000:ℚ), (218169159/500000000:ℚ)], ![(111195039/500000000:ℚ), (69365723/200000000:ℚ), (430781307/1000000000:ℚ)], ![(102830287/500000000:ℚ), (356727639/1000000000:ℚ), (437611787/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (1/4:ℚ), (1/4:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (13/50:ℚ), (13/50:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(288852007/1000000000:ℚ), (57178829/200000000:ℚ), (53156731/125000000:ℚ)], ![(282670777/1000000000:ℚ), (140456561/500000000:ℚ), (436416101/1000000000:ℚ)], ![(2232653/12500000:ℚ), (390624873/1000000000:ℚ), (430762887/1000000000:ℚ)], ![(161179587/1000000000:ℚ), (402453559/1000000000:ℚ), (218183427/500000000:ℚ)], ![(138354603/500000000:ℚ), (274545119/1000000000:ℚ), (17949827/40000000:ℚ)], ![(267683731/1000000000:ℚ), (66653157/250000000:ℚ), (465703641/1000000000:ℚ)], ![(5634237/31250000:ℚ), (91896553/250000000:ℚ), (113029551/250000000:ℚ)], ![(161179587/1000000000:ℚ), (1490411/4000000:ℚ), (466217663/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip011Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip101Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

