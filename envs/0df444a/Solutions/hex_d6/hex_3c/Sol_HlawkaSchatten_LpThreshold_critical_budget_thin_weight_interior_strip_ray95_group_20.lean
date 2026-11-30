-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:40:14.36013+00:00
-- url     : https://prove2.me/submissions/3ea0c8e0-05db-4361-a4f9-655d1865e1ef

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

namespace HlawkaSeamThinStrip011Chart0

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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (21972439/33554432:ℚ) (5111759005708,5111759005734) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (45136425/33554432:ℚ) (15999526805374,15999526805428) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (13207647/33554432:ℚ) (2281444715274,2281444715300) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (37124001/33554432:ℚ) (11737824043059,11737824043075) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (29984863/33554432:ℚ) (8367159209495,8367159209508) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3803215/8388608:ℚ) (2854325720514,2854325720541) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (8779697/8388608:ℚ) (10748944435893,10748944435901) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (7997519/8388608:ℚ) (9271209721359,9271209721367) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (7706677/33554432:ℚ) (971392674081,971392674099) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (25847755/33554432:ℚ) (6612730975235,6612730975257) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (24483893/33554432:ℚ) (6068300850250,6068300850274) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(12735349/16777216:ℚ), (4146247/8388608:ℚ), (1070517/4194304:ℚ)]

private def mixed_0000 : ℚ := (1258609/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9664727/33554432:ℚ) (1390695963687,1390695963709) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (23889705/33554432:ℚ) (5836547868115,5836547868139) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (43219159/33554432:ℚ) (14935826282097,14935826282141) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (226695/4194304:ℚ) (98063422870,98063422876) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1870457/4194304:ℚ) (2780573327768,2780573327795) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (2323847/4194304:ℚ) (3922225914398,3922225914425) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4420999/4194304:ℚ) (10870087859551,10870087859560) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(10739609/16777216:ℚ), (2150507/8388608:ℚ), (537441/8388608:ℚ)]

private def mixed_0001 : ℚ := (-43123/524288:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw31 := cornerPower qLo qHi (1014983/4194304:ℚ) (1055223139377,1055223139396) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (4227897/4194304:ℚ) (10127239782371,10127239782374) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (4160711/4194304:ℚ) (9873354956261,9873354956265) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (495367/4194304:ℚ) (338515258468,338515258479) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2650361/4194304:ℚ) (4830921750903,4830921750929) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (3641095/4194304:ℚ) (7991698498961,7991698498976) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (2592519/4194304:ℚ) (4664887489881,4664887489908) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_00100 : Fin 3 → ℚ := ![(14183525/16777216:ℚ), (2787861/4194304:ℚ), (1794605/4194304:ℚ)]

private def mixed_00100 : ℚ := (672021/1048576:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw41,pw42,pw29] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half false false

private def pw43 := cornerPower qLo qHi (1122681/8388608:ℚ) (412705837797,412705837809) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (8314503/8388608:ℚ) (9860346556182,9860346556186) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (8462713/8388608:ℚ) (10140376986070,10140376986074) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw43,pw44,pw45,pw43]⟩

private def pw46 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (6520815/33554432:ℚ) (745386596541,745386596557) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (27033617/33554432:ℚ) (7099994776322,7099994776341) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (31686639/33554432:ℚ) (9132214285939,9132214285947) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (14909423/33554432:ℚ) (2764617534142,2764617534168) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw46,pw13,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (3838687/33554432:ℚ) (321848368868,321848368878) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (25521441/33554432:ℚ) (6480904288755,6480904288777) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (33198815/33554432:ℚ) (9832543766395,9832543766399) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (12227295/33554432:ℚ) (2018931252344,2018931252369) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw46,pw38,![pw51,pw52,pw53,pw54]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw29.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0010100 : Fin 3 → ℚ := ![(4704675/4194304:ℚ), (4489279/4194304:ℚ), (564015/524288:ℚ)]

private def mixed_0010100 : ℚ := (236753/131072:ℚ)

private def form_0010100 : CornerBilinear := cornerBilinearOf 0 shift_0010100 mixed_0010100

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100) (cross:=mixed_0010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100) (ps:=profiles) box_0010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw57,pw57,pw27] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw58 := cornerPower qLo qHi (1157817/16777216:ℚ) (144454734656,144454734663) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (9327943/16777216:ℚ) (3944020378773,3944020378800) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (15837881/16777216:ℚ) (9127246253414,9127246253422) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (9546425/16777216:ℚ) (4091435981326,4091435981354) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw58,pw59,pw60,pw61]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_0010101 : Fin 3 → ℚ := ![(8234547/8388608:ℚ), (3706077/4194304:ℚ), (1259751/1048576:ℚ)]

private def mixed_0010101 : ℚ := (517413/262144:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 0 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw63,pw42,pw64] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private def box_0010110 : RayRectangle := box_001011.half false false

private def pw65 := cornerPower qLo qHi (307821/33554432:ℚ) (5898146324,5898146327) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (33246611/33554432:ℚ) (9854989647016,9854989647020) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (33862253/33554432:ℚ) (10145790624064,10145790624068) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw65,pw66,pw67,pw65]⟩

private def pw68 := cornerPower qLo qHi (189017/33554432:ℚ) (2722855782,2722855786) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (24976807/33554432:ℚ) (6263069697798,6263069697821) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (33743449/33554432:ℚ) (10089430232627,10089430232630) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (8577625/33554432:ℚ) (1151053259404,1151053259424) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw46,pw19,![pw68,pw69,pw70,pw71]⟩

private def gap6Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_0010110 : Fin 3 → ℚ := ![(16609821/16777216:ℚ), (1018875/1048576:ℚ), (47181/2097152:ℚ)]

private def mixed_0010110 : ℚ := (533233/524288:ℚ)

private def form_0010110 : CornerBilinear := cornerBilinearOf 0 shift_0010110 mixed_0010110

private theorem check_0010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010110) (cross:=mixed_0010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010110) (ps:=profiles) box_0010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw42,pw57,pw73] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw74 := cornerPower qLo qHi (4863/2097152:ℚ) (666896842,666896845) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1043713/2097152:ℚ) (3308864558907,3308864558934) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (2102015/2097152:ℚ) (10036777965948,10036777965951) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1053439/2097152:ℚ) (3357868579171,3357868579199) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0010111 : Fin 3 → ℚ := ![(8316303/8388608:ℚ), (4083095/4194304:ℚ), (1341507/1048576:ℚ)]

private def mixed_0010111 : ℚ := (352961/131072:ℚ)

private def form_0010111 : CornerBilinear := cornerBilinearOf 0 shift_0010111 mixed_0010111

private theorem check_0010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010111) (cross:=mixed_0010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010111) (ps:=profiles) box_0010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw78,pw57,pw79] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw80 := cornerPower qLo qHi (4266497/33554432:ℚ) (380525047454,380525047465) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (20899327/33554432:ℚ) (4721759140485,4721759140512) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (21043713/33554432:ℚ) (4773566498002,4773566498029) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (29432321/33554432:ℚ) (8124102741778,8124102741792) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (1613461/33554432:ℚ) (81476623707,81476623712) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (15163755/33554432:ℚ) (2839736671628,2839736671655) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (26779285/33554432:ℚ) (6994416242307,6994416242327) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw84,pw85,pw86,pw86]⟩

private def pw87 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(14478871/16777216:ℚ), (1467767/2097152:ℚ), (2631973/4194304:ℚ)]

private def mixed_001100 : ℚ := (1090705/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 0 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw78,pw87,pw17] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw88 := cornerPower qLo qHi (344749/33554432:ℚ) (7058351117,7058351120) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (12238163/33554432:ℚ) (2021776189224,2021776189249) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (29704877/33554432:ℚ) (8243666300703,8243666300717) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (25510573/33554432:ℚ) (6476530629556,6476530629578) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw88,pw89,pw90,pw91]⟩

private def shift_0011010 : Fin 3 → ℚ := ![(7130479/8388608:ℚ), (2602009/4194304:ℚ), (603515/1048576:ℚ)]

private def mixed_0011010 : ℚ := (189295/262144:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt11 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw15,pw18,pw63] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011011 : RayRectangle := box_001101.half true true

private def box_00110110 : RayRectangle := box_0011011.half true false

private def pw92 := cornerPower qLo qHi (1575591/33554432:ℚ) (78466479199,78466479204) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (17298777/33554432:ℚ) (3499061863949,3499061863977) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (33032871/33554432:ℚ) (9754760169263,9754760169268) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (18352807/33554432:ℚ) (3842949761504,3842949761532) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw55,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (243/2097152:ℚ) (5774974,5774977) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (655117/2097152:ℚ) (1581615640403,1581615640426) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1966323/2097152:ℚ) (9029435398242,9029435398251) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (1573107/2097152:ℚ) (6339910466048,6339910466071) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw13,pw55,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw101.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_00110110 : Fin 3 → ℚ := ![(7633861/8388608:ℚ), (3021783/4194304:ℚ), (1106897/1048576:ℚ)]

private def mixed_00110110 : ℚ := (199591/131072:ℚ)

private def form_00110110 : CornerBilinear := cornerBilinearOf 0 shift_00110110 mixed_00110110

private theorem check_00110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110110) (cross:=mixed_00110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110110) (ps:=profiles) box_00110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw103,pw42,pw78] (by decide +kernel) (gx:=gap2Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00110111 : RayRectangle := box_0011011.half true true

private def pw104 := cornerPower qLo qHi (234467/16777216:ℚ) (11493916804,11493916808) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (4428771/16777216:ℚ) (1211154555352,1211154555372) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16542749/16777216:ℚ) (9779403542679,9779403542683) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (12348445/16777216:ℚ) (6152185291555,6152185291579) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw104,pw105,pw106,pw107]⟩

private def gap8Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_00110111 : Fin 3 → ℚ := ![(3940385/4194304:ℚ), (1823781/2097152:ℚ), (1600715/1048576:ℚ)]

private def mixed_00110111 : ℚ := (1024961/262144:ℚ)

private def form_00110111 : CornerBilinear := cornerBilinearOf 0 shift_00110111 mixed_00110111

private theorem check_00110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110111) (cross:=mixed_00110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110111) (ps:=profiles) box_00110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt14 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw108,pw57,pw78] (by decide +kernel) (gx:=gap2Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_split box_0011011 true check_00110110 check_00110111

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw109 := cornerPower qLo qHi (237957/33554432:ℚ) (3922086032,3922086035) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (8626565/33554432:ℚ) (1161479671375,1161479671395) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (24927867/33554432:ℚ) (6243630235266,6243630235289) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33316475/33554432:ℚ) (9887833038276,9887833038280) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw109,pw110,pw111,pw112]⟩

private def gap9Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001110 : Fin 3 → ℚ := ![(7243871/8388608:ℚ), (2944405/4194304:ℚ), (2142787/4194304:ℚ)]

private def mixed_001110 : ℚ := (601519/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 0 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt5 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw64,pw63,pw28] (by decide +kernel) (gx:=gap9Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw113 := cornerPower qLo qHi (210631/33554432:ℚ) (3232598988,3232598991) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (12372281/33554432:ℚ) (2057006025676,2057006025701) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (25376455/33554432:ℚ) (6422646674569,6422646674591) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (29570759/33554432:ℚ) (8184751494166,8184751494180) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (1420005/33554432:ℚ) (66545298147,66545298152) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (5614309/33554432:ℚ) (587963264043,587963264057) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32134427/33554432:ℚ) (9337604260631,9337604260638) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (27940123/33554432:ℚ) (7481028012926,7481028012943) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw38,pw19,![pw117,pw118,pw119,pw120]⟩

private def shift_0011110 : Fin 3 → ℚ := ![(3601535/4194304:ℚ), (1146081/2097152:ℚ), (3015427/4194304:ℚ)]

private def mixed_0011110 : ℚ := (451759/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 0 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt20 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw27,pw42,pw17] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def pw121 := cornerPower qLo qHi (461741/4194304:ℚ) (302824850430,302824850440) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (3732563/4194304:ℚ) (8312224764721,8312224764734) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw121,pw121,pw122,pw122]⟩

private def shift_0011111 : Fin 3 → ℚ := ![(1635411/2097152:ℚ), (-176771/2097152:ℚ), (738333/4194304:ℚ)]

private def mixed_0011111 : ℚ := (-1825335/524288:ℚ)

private def form_0011111 : CornerBilinear := cornerBilinearOf 0 shift_0011111 mixed_0011111

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111) (cross:=mixed_0011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111) (ps:=profiles) box_0011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw73,pw18,pw42] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half true false

private def box_0100000 : RayRectangle := box_010000.half false false

private def pw123 := cornerPower qLo qHi (156543/8388608:ℚ) (18176517774,18176517778) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (7496575/8388608:ℚ) (8367794771331,8367794771344) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (9280641/8388608:ℚ) (11737103925067,11737103925083) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw123,pw124,pw125,pw123]⟩

private def pw126 := cornerPower qLo qHi (261135/4194304:ℚ) (122704481974,122704481981) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2882575/4194304:ℚ) (5518771781976,5518771782001) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (4457457/4194304:ℚ) (11012507380828,11012507380838) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (787441/4194304:ℚ) (705694706395,705694706410) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw46,pw38,![pw126,pw127,pw128,pw129]⟩

private def gap10Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_0100000 : Fin 3 → ℚ := ![(16609821/16777216:ℚ), (1018875/1048576:ℚ), (-4213257/2097152:ℚ)]

private def mixed_0100000 : ℚ := (-168013/65536:ℚ)

private def form_0100000 : CornerBilinear := cornerBilinearOf 0 shift_0100000 mixed_0100000

private theorem check_0100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100000) (cross:=mixed_0100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100000) (ps:=profiles) box_0100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt25 pt13 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw42,pw41,pw130] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0100001 : RayRectangle := box_010000.half false true

private def pw131 := cornerPower qLo qHi (4008809/33554432:ℚ) (344746905698,344746905708) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (16591721/33554432:ℚ) (3275109446127,3275109446155) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (33739927/33554432:ℚ) (10087761171450,10087761171453) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (12768407/33554432:ℚ) (2162364258828,2162364258853) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0100001 : Fin 3 → ℚ := ![(8316303/8388608:ℚ), (4083095/4194304:ℚ), (-5606505/2097152:ℚ)]

private def mixed_0100001 : ℚ := (-226065/65536:ℚ)

private def form_0100001 : CornerBilinear := cornerBilinearOf 0 shift_0100001 mixed_0100001

private theorem check_0100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100001) (cross:=mixed_0100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100001) (ps:=profiles) box_0100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt26 pt14 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw29,pw135,pw108] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000 :=
  adaptiveCornerCheck_split box_010000 false check_0100000 check_0100001

private def box_010001 : RayRectangle := box_01000.half true true

private def pw136 := cornerPower qLo qHi (1796539/33554432:ℚ) (96608688085,96608688091) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (26962363/33554432:ℚ) (7070356901419,7070356901438) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (40146501/33554432:ℚ) (13288167846757,13288167846785) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw136,pw137,pw138,pw136]⟩

private def pw139 := cornerPower qLo qHi (5923935/33554432:ℚ) (640179798014,640179798029) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (14312543/33554432:ℚ) (2591262635793,2591262635819) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (36019105/33554432:ℚ) (11188965671233,11188965671244) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (10853281/33554432:ℚ) (1671356380484,1671356380507) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw139,pw140,pw141,pw142]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw143 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw144 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_010001 : Fin 3 → ℚ := ![(12045655/16777216:ℚ), (2875365/4194304:ℚ), (-562733/2097152:ℚ)]

private def mixed_010001 : ℚ := (-744759/1048576:ℚ)

private def form_010001 : CornerBilinear := cornerBilinearOf 0 shift_010001 mixed_010001

private theorem check_010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001) (cross:=mixed_010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001) (ps:=profiles) box_010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw17,pw144,pw40] (by decide +kernel) (gx:=gap0Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_01000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_split box_01000 true check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def pw145 := cornerPower qLo qHi (4952829/33554432:ℚ) (482014512392,482014512405) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (21730045/33554432:ℚ) (5022669354726,5022669354752) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (45378819/33554432:ℚ) (16135922902225,16135922902280) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw145,pw146,pw147,pw145]⟩

private def pw148 := cornerPower qLo qHi (5123953/16777216:ℚ) (1526027726013,1526027726035) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (20041871/16777216:ℚ) (13255258917308,13255258917336) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (3264655/16777216:ℚ) (746926265991,746926266007) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw148,pw148,pw149,pw150]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw151 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw152 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_01001 : Fin 3 → ℚ := ![(12217537/16777216:ℚ), (5428893/8388608:ℚ), (-324337/1048576:ℚ)]

private def mixed_01001 : ℚ := (-1167681/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 0 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw63,pw16,pw152] (by decide +kernel) (gx:=gap0Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def box_0101000 : RayRectangle := box_010100.half true false

private def box_01010000 : RayRectangle := box_0101000.half true false

private def pw153 := cornerPower qLo qHi (2023905/33554432:ℚ) (116692649308,116692649315) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (16703969/33554432:ℚ) (3310297049138,3310297049166) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (33627679/33554432:ℚ) (10034620716531,10034620716534) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (14753311/33554432:ℚ) (2718877603519,2718877603546) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw55,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (265599/4194304:ℚ) (126045658627,126045658634) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1052031/4194304:ℚ) (1116919327156,1116919327175) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (4190849/4194304:ℚ) (9986947236154,9986947236157) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (2880129/4194304:ℚ) (5511351345484,5511351345509) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw55,![pw157,pw158,pw159,pw160]⟩

private def gap13Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010000 : Fin 3 → ℚ := ![(3940385/4194304:ℚ), (1823781/2097152:ℚ), (-161427/1048576:ℚ)]

private def mixed_01010000 : ℚ := (445855/262144:ℚ)

private def form_01010000 : CornerBilinear := cornerBilinearOf 0 shift_01010000 mixed_01010000

private theorem check_01010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010000) (cross:=mixed_01010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010000) (ps:=profiles) box_01010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt32 pt20 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw14,pw57,pw29] (by decide +kernel) (gx:=gap2Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_01010001 : RayRectangle := box_0101000.half true true

private def pw161 := cornerPower qLo qHi (4232899/33554432:ℚ) (375786538713,375786538724) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (8427203/33554432:ℚ) (1119224481096,1119224481116) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (33515837/33554432:ℚ) (9981775568363,9981775568366) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (20932925/33554432:ℚ) (4733795857660,4733795857687) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw161,pw162,pw163,pw164]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw101.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw165 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_01010001 : Fin 3 → ℚ := ![(16782847/16777216:ℚ), (1054155/1048576:ℚ), (-591367/524288:ℚ)]

private def mixed_01010001 : ℚ := (-123203/262144:ℚ)

private def form_01010001 : CornerBilinear := cornerBilinearOf 0 shift_01010001 mixed_01010001

private theorem check_01010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010001) (cross:=mixed_01010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010001) (ps:=profiles) box_01010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt27 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw14,pw57,pw165] (by decide +kernel) (gx:=gap2Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101000 :=
  adaptiveCornerCheck_split box_0101000 true check_01010000 check_01010001

private def box_0101001 : RayRectangle := box_010100.half true true

private def pw166 := cornerPower qLo qHi (8320947/33554432:ℚ) (1096940189690,1096940189709) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (33622093/33554432:ℚ) (10031978898558,10031978898561) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16844877/33554432:ℚ) (3354665154704,3354665154732) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw166,pw166,pw167,pw168]⟩

private def shift_0101001 : Fin 3 → ℚ := ![(18581197/16777216:ℚ), (191973/131072:ℚ), (-2081909/1048576:ℚ)]

private def mixed_0101001 : ℚ := (-1086461/262144:ℚ)

private def form_0101001 : CornerBilinear := cornerBilinearOf 0 shift_0101001 mixed_0101001

private theorem check_0101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101001) (cross:=mixed_0101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101001) (ps:=profiles) box_0101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw14,pw135,pw64] (by decide +kernel) (gx:=gap2Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_split box_010100 true check_0101000 check_0101001

private def box_010101 : RayRectangle := box_01010.half true true

private def pw169 := cornerPower qLo qHi (13610359/33554432:ℚ) (2392678804919,2392678804945) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (5221751/33554432:ℚ) (524149686163,524149686177) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (36721289/33554432:ℚ) (11536653589760,11536653589774) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (11555465/33554432:ℚ) (1845958161476,1845958161500) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_010101 : Fin 3 → ℚ := ![(6157055/8388608:ℚ), (2762733/4194304:ℚ), (-2060549/4194304:ℚ)]

private def mixed_010101 : ℚ := (-965441/1048576:ℚ)

private def form_010101 : CornerBilinear := cornerBilinearOf 0 shift_010101 mixed_010101

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101) (cross:=mixed_010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101) (ps:=profiles) box_010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw173,pw144,pw108] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private def box_01011000 : RayRectangle := box_0101100.half true false

private def box_010110000 : RayRectangle := box_01011000.half true false

private def box_0101100000 : RayRectangle := box_010110000.half true false

private def pw174 := cornerPower qLo qHi (1498993/33554432:ℚ) (72506913372,72506913377) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (8839025/33554432:ℚ) (1207143946937,1207143946957) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (33104015/33554432:ℚ) (9788079859244,9788079859248) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (23666831/33554432:ℚ) (5750481104781,5750481104806) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw100,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (1870133/33554432:ℚ) (102955924781,102955924787) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (5015861/33554432:ℚ) (491773338706,491773338719) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (32732875/33554432:ℚ) (9614721444344,9614721444350) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (27489995/33554432:ℚ) (7290906113535,7290906113553) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw38,pw100,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap15Cap : ℚ := 4*(pw182.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw182 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw183 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_0101100000 : Fin 3 → ℚ := ![(3601535/4194304:ℚ), (1146081/2097152:ℚ), (654091/524288:ℚ)]

private def mixed_0101100000 : ℚ := (579931/65536:ℚ)

private def form_0101100000 : CornerBilinear := cornerBilinearOf 0 shift_0101100000 mixed_0101100000

private theorem check_0101100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101100000) (cross:=mixed_0101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101100000) (ps:=profiles) box_0101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt37 pt23 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw130,pw42,pw183] (by decide +kernel) (gx:=gap4Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0101100001 : RayRectangle := box_010110000.half true true

private def pw184 := cornerPower qLo qHi (2573119/33554432:ℚ) (170728938825,170728938832) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (4670271/33554432:ℚ) (439162993116,439162993128) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (33078465/33554432:ℚ) (9776108907757,9776108907761) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (26787009/33554432:ℚ) (6997614035604,6997614035623) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw188.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw188 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101100001 : Fin 3 → ℚ := ![(3829029/4194304:ℚ), (1803199/2097152:ℚ), (-255885/524288:ℚ)]

private def mixed_0101100001 : ℚ := (-77187/65536:ℚ)

private def form_0101100001 : CornerBilinear := cornerBilinearOf 0 shift_0101100001 mixed_0101100001

private theorem check_0101100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101100001) (cross:=mixed_0101100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101100001) (ps:=profiles) box_0101100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt33 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw130,pw42,pw183] (by decide +kernel) (gx:=gap4Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_010110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110000 :=
  adaptiveCornerCheck_split box_010110000 true check_0101100000 check_0101100001

private def box_010110001 : RayRectangle := box_01011000.half true true

private def pw189 := cornerPower qLo qHi (4572709/33554432:ℚ) (424711460211,424711460223) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (33176027/33554432:ℚ) (9821848753775,9821848753780) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (24787419/33554432:ℚ) (6187966828013,6187966828036) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw189,pw189,pw190,pw191]⟩

private def shift_010110001 : Fin 3 → ℚ := ![(15646843/16777216:ℚ), (385077/524288:ℚ), (-842497/1048576:ℚ)]

private def mixed_010110001 : ℚ := (108517/131072:ℚ)

private def form_010110001 : CornerBilinear := cornerBilinearOf 0 shift_010110001 mixed_010110001

private theorem check_010110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110001) (cross:=mixed_010110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110001) (ps:=profiles) box_010110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw130,pw42,pw63] (by decide +kernel) (gx:=gap4Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_01011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011000 :=
  adaptiveCornerCheck_split box_01011000 true check_010110000 check_010110001

private def box_01011001 : RayRectangle := box_0101100.half true true

private def pw192 := cornerPower qLo qHi (8574859/33554432:ℚ) (1150465013969,1150465013988) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (4380555/33554432:ℚ) (396774051719,396774051731) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (33368181/33554432:ℚ) (9912166229037,9912166229040) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (20785269/33554432:ℚ) (4680981511944,4680981511971) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw192,pw193,pw194,pw195]⟩

private def shift_01011001 : Fin 3 → ℚ := ![(15780949/16777216:ℚ), (417861/524288:ℚ), (-454775/524288:ℚ)]

private def mixed_01011001 : ℚ := (42949/131072:ℚ)

private def form_01011001 : CornerBilinear := cornerBilinearOf 0 shift_01011001 mixed_01011001

private theorem check_01011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011001) (cross:=mixed_01011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011001) (ps:=profiles) box_01011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw130,pw57,pw29] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_split box_0101100 true check_01011000 check_01011001

private def box_0101101 : RayRectangle := box_010110.half false true

private def box_01011010 : RayRectangle := box_0101101.half true false

private def box_010110100 : RayRectangle := box_01011010.half true false

private def box_0101101000 : RayRectangle := box_010110100.half false false

private def box_01011010000 : RayRectangle := box_0101101000.half true false

private def pw196 := cornerPower qLo qHi (2504557/33554432:ℚ) (163575099244,163575099252) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (4601709/33554432:ℚ) (428988482675,428988482687) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (31049875/33554432:ℚ) (8843059703651,8843059703661) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (28952723/33554432:ℚ) (7915284827189,7915284827204) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw55,pw19,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (169079/2097152:ℚ) (184833092186,184833092194) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (234615/2097152:ℚ) (310646289035,310646289045) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1993609/2097152:ℚ) (9228833186287,9228833186295) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1797001/2097152:ℚ) (7828493496314,7828493496330) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw55,pw100,![pw200,pw201,pw202,pw203]⟩

private def shift_01011010000 : Fin 3 → ℚ := ![(13188107/16777216:ℚ), (-4497/131072:ℚ), (286501/262144:ℚ)]

private def mixed_01011010000 : ℚ := (249421/32768:ℚ)

private def form_01011010000 : CornerBilinear := cornerBilinearOf 0 shift_01011010000 mixed_01011010000

private theorem check_01011010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010000) (cross:=mixed_01011010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010000) (ps:=profiles) box_01011010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt38 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw143,pw42,pw87] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01011010001 : RayRectangle := box_0101101000.half true true

private def pw204 := cornerPower qLo qHi (3256717/33554432:ℚ) (248016595117,248016595126) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (32394867/33554432:ℚ) (9457835880709,9457835880716) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (28200563/33554432:ℚ) (7591853728464,7591853728481) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw204,pw204,pw205,pw206]⟩

private def shift_01011010001 : Fin 3 → ℚ := ![(13636741/16777216:ℚ), (7739/131072:ℚ), (7773/32768:ℚ)]

private def mixed_01011010001 : ℚ := (151533/32768:ℚ)

private def form_01011010001 : CornerBilinear := cornerBilinearOf 0 shift_01011010001 mixed_01011010001

private theorem check_01011010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010001) (cross:=mixed_01011010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010001) (ps:=profiles) box_01011010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw72,pw42,pw87] (by decide +kernel) (gx:=gap7Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0101101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101000 :=
  adaptiveCornerCheck_split box_0101101000 true check_01011010000 check_01011010001

private def box_0101101001 : RayRectangle := box_010110100.half false true

private def pw207 := cornerPower qLo qHi (4317327/33554432:ℚ) (387735443510,387735443522) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (2220175/33554432:ℚ) (135130807438,135130807444) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (31334257/33554432:ℚ) (8971773222610,8971773222619) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (29237105/33554432:ℚ) (8038863182452,8038863182466) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw19,pw55,![pw207,pw208,pw209,pw210]⟩

private def shift_0101101001 : Fin 3 → ℚ := ![(1635411/2097152:ℚ), (-140795/1048576:ℚ), (425177/1048576:ℚ)]

private def mixed_0101101001 : ℚ := (128761/65536:ℚ)

private def form_0101101001 : CornerBilinear := cornerBilinearOf 0 shift_0101101001 mixed_0101101001

private theorem check_0101101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101101001) (cross:=mixed_0101101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101101001) (ps:=profiles) box_0101101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt24 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw72,pw18,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110100 :=
  adaptiveCornerCheck_split box_010110100 false check_0101101000 check_0101101001

private def box_010110101 : RayRectangle := box_01011010.half true true

private def box_0101101010 : RayRectangle := box_010110101.half false false

private def pw211 := cornerPower qLo qHi (4681211/33554432:ℚ) (440794606722,440794606734) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (2584059/33554432:ℚ) (171880860599,171880860607) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33067525/33554432:ℚ) (9770984838601,9770984838606) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (26776069/33554432:ℚ) (6993084953523,6993084953543) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw211,pw212,pw213,pw214]⟩

private def shift_0101101010 : Fin 3 → ℚ := ![(13686299/16777216:ℚ), (-105059/524288:ℚ), (99589/524288:ℚ)]

private def mixed_0101101010 : ℚ := (71887/8192:ℚ)

private def form_0101101010 : CornerBilinear := cornerBilinearOf 0 shift_0101101010 mixed_0101101010

private theorem check_0101101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101101010) (cross:=mixed_0101101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101101010) (ps:=profiles) box_0101101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw72,pw42,pw183] (by decide +kernel) (gx:=gap7Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0101101011 : RayRectangle := box_010110101.half false true

private def box_01011010110 : RayRectangle := box_0101101011.half false false

private def pw215 := cornerPower qLo qHi (3762543/33554432:ℚ) (311788569334,311788569344) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (2713967/33554432:ℚ) (185776427990,185776427998) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (31889041/33554432:ℚ) (9224842568415,9224842568423) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (28743313/33554432:ℚ) (7824738068516,7824738068532) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw100,pw55,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (4863347/33554432:ℚ) (468285014314,468285014326) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (1717619/33554432:ℚ) (89969200476,89969200482) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (32885389/33554432:ℚ) (9685821889382,9685821889387) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (27642509/33554432:ℚ) (7355121508654,7355121508673) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw100,pw38,![pw219,pw220,pw221,pw222]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw188.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw188 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011010110 : Fin 3 → ℚ := ![(13285961/16777216:ℚ), (-76307/131072:ℚ), (135731/524288:ℚ)]

private def mixed_01011010110 : ℚ := (161845/16384:ℚ)

private def form_01011010110 : CornerBilinear := cornerBilinearOf 0 shift_01011010110 mixed_01011010110

private theorem check_01011010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010110) (cross:=mixed_01011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010110) (ps:=profiles) box_01011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw56,pw42,pw87] (by decide +kernel) (gx:=gap17Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_01011010111 : RayRectangle := box_0101101011.half false true

private def pw223 := cornerPower qLo qHi (677351/4194304:ℚ) (555844842449,555844842463) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (153063/4194304:ℚ) (52620778355,52620778359) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (4041241/4194304:ℚ) (9427803802672,9427803802678) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (3516953/4194304:ℚ) (7564163792803,7564163792820) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw19,pw38,![pw223,pw224,pw225,pw226]⟩

private def gap18Cap : ℚ := 4*(pw182.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw182 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01011010111 : Fin 3 → ℚ := ![(6780685/8388608:ℚ), (-29819/524288:ℚ), (-52905/1048576:ℚ)]

private def mixed_01011010111 : ℚ := (-677/32768:ℚ)

private def form_01011010111 : CornerBilinear := cornerBilinearOf 0 shift_01011010111 mixed_01011010111

private theorem check_01011010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010111) (cross:=mixed_01011010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010111) (ps:=profiles) box_01011010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt45 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw102,pw42,pw87] (by decide +kernel) (gx:=gap18Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0101101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101011 :=
  adaptiveCornerCheck_split box_0101101011 false check_01011010110 check_01011010111

private theorem check_010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110101 :=
  adaptiveCornerCheck_split box_010110101 false check_0101101010 check_0101101011

private theorem check_01011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011010 :=
  adaptiveCornerCheck_split box_01011010 true check_010110100 check_010110101

private def box_01011011 : RayRectangle := box_0101101.half true true

private def box_010110110 : RayRectangle := box_01011011.half false false

private def pw227 := cornerPower qLo qHi (8796811/33554432:ℚ) (1198019160155,1198019160175) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (2505355/33554432:ℚ) (163657712288,163657712296) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (33146229/33554432:ℚ) (9807870244622,9807870244626) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (22660469/33554432:ℚ) (5367771398865,5367771398891) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw227,pw228,pw229,pw230]⟩

private def shift_010110110 : Fin 3 → ℚ := ![(16216553/16777216:ℚ), (263381/262144:ℚ), (-1065949/1048576:ℚ)]

private def mixed_010110110 : ℚ := (-56725/65536:ℚ)

private def form_010110110 : CornerBilinear := cornerBilinearOf 0 shift_010110110 mixed_010110110

private theorem check_010110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110110) (cross:=mixed_010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110110) (ps:=profiles) box_010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt46 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw72,pw42,pw63] (by decide +kernel) (gx:=gap7Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_010110111 : RayRectangle := box_01011011.half false true

private def box_0101101110 : RayRectangle := box_010110111.half false false

private def pw231 := cornerPower qLo qHi (4412367/16777216:ℚ) (1204052008464,1204052008484) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (742351/16777216:ℚ) (71414348780,71414348786) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (16559153/16777216:ℚ) (9794777984640,9794777984644) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (11840561/16777216:ℚ) (5755985661746,5755985661770) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw100,pw13,![pw231,pw232,pw233,pw234]⟩

private def shift_0101101110 : Fin 3 → ℚ := ![(15538907/16777216:ℚ), (187939/524288:ℚ), (-855011/1048576:ℚ)]

private def mixed_0101101110 : ℚ := (154213/65536:ℚ)

private def form_0101101110 : CornerBilinear := cornerBilinearOf 0 shift_0101101110 mixed_0101101110

private theorem check_0101101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101101110) (cross:=mixed_0101101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101101110) (ps:=profiles) box_0101101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt50 pt48 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw102,pw42,pw183] (by decide +kernel) (gx:=gap17Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0101101111 : RayRectangle := box_010110111.half false true

private def box_01011011110 : RayRectangle := box_0101101111.half true false

private def pw235 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (419707/2097152:ℚ) (780930781272,780930781288) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (92027/2097152:ℚ) (70481185783,70481185788) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2070661/2097152:ℚ) (9800530225887,9800530225891) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1611909/2097152:ℚ) (6589547676645,6589547676667) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw100,pw235,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (106609/524288:ℚ) (800867933665,800867933681) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (8305/524288:ℚ) (14018531188,14018531192) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (515983/524288:ℚ) (9750099302377,9750099302382) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (417679/524288:ℚ) (6974626697501,6974626697520) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw19,pw235,![pw240,pw241,pw242,pw243]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw56.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011011110 : Fin 3 → ℚ := ![(1770843/2097152:ℚ), (-926767/524288:ℚ), (-44449/131072:ℚ)]

private def mixed_01011011110 : ℚ := (447797/32768:ℚ)

private def form_01011011110 : CornerBilinear := cornerBilinearOf 0 shift_01011011110 mixed_01011011110

private theorem check_01011011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011011110) (cross:=mixed_01011011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011011110) (ps:=profiles) box_01011011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw101,pw42,pw183] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_01011011111 : RayRectangle := box_0101101111.half true true

private def pw244 := cornerPower qLo qHi (8867335/33554432:ℚ) (1213277611532,1213277611552) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (478727/33554432:ℚ) (11876678202,11876678205) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (33075705/33554432:ℚ) (9774816087472,9774816087476) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (24687097/33554432:ℚ) (6148319205544,6148319205567) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw244,pw245,pw246,pw247]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw143.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw143 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011011111 : Fin 3 → ℚ := ![(16087317/16777216:ℚ), (221435/524288:ℚ), (-995783/1048576:ℚ)]

private def mixed_01011011111 : ℚ := (65063/32768:ℚ)

private def form_01011011111 : CornerBilinear := cornerBilinearOf 0 shift_01011011111 mixed_01011011111

private theorem check_01011011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011011111) (cross:=mixed_01011011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011011111) (ps:=profiles) box_01011011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt51 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw101,pw42,pw63] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_0101101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101111 :=
  adaptiveCornerCheck_split box_0101101111 true check_01011011110 check_01011011111

private theorem check_010110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110111 :=
  adaptiveCornerCheck_split box_010110111 false check_0101101110 check_0101101111

private theorem check_01011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011011 :=
  adaptiveCornerCheck_split box_01011011 false check_010110110 check_010110111

private theorem check_0101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_split box_0101101 true check_01011010 check_01011011

private theorem check_010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private def pw248 := cornerPower qLo qHi (15594569/33554432:ℚ) (2968668485341,2968668485368) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (3011657/33554432:ℚ) (219094972454,219094972463) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (34737079/33554432:ℚ) (10564360978350,10564360978357) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (13765559/33554432:ℚ) (2436066772308,2436066772334) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw248,pw249,pw250,pw251]⟩

private def shift_0101110 : Fin 3 → ℚ := ![(16698453/16777216:ℚ), (1786769/1048576:ℚ), (-569463/524288:ℚ)]

private def mixed_0101110 : ℚ := (-865149/262144:ℚ)

private def form_0101110 : CornerBilinear := cornerBilinearOf 0 shift_0101110 mixed_0101110

private theorem check_0101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101110) (cross:=mixed_0101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101110) (ps:=profiles) box_0101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt41 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw39,pw41,pw64] (by decide +kernel) (gx:=gap4Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0101111 : RayRectangle := box_010111.half false true

private def box_01011110 : RayRectangle := box_0101111.half false false

private def box_010111100 : RayRectangle := box_01011110.half true false

private def pw252 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (6172343/16777216:ℚ) (2049739083776,2049739083801) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (1978039/16777216:ℚ) (337587237612,337587237622) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (16896329/16777216:ℚ) (10112760830390,10112760830394) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (8507721/16777216:ℚ) (3408662541255,3408662541283) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw38,pw252,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (3082863/8388608:ℚ) (2046257375009,2046257375034) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (461423/8388608:ℚ) (100831455159,100831455165) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (8451473/8388608:ℚ) (10119038627050,10119038627054) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (4781457/8388608:ℚ) (4102642419427,4102642419454) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw55,pw252,![pw257,pw258,pw259,pw260]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010111100 : Fin 3 → ℚ := ![(14357363/16777216:ℚ), (89063/262144:ℚ), (-1202303/2097152:ℚ)]

private def mixed_010111100 : ℚ := (117593/65536:ℚ)

private def form_010111100 : CornerBilinear := cornerBilinearOf 0 shift_010111100 mixed_010111100

private theorem check_010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010111100) (cross:=mixed_010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010111100) (ps:=profiles) box_010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt56 pt50 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw72,pw57,pw165] (by decide +kernel) (gx:=gap7Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_010111101 : RayRectangle := box_01011110.half true true

private def pw261 := cornerPower qLo qHi (16442105/33554432:ℚ) (3228423836841,3228423836869) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1762041/33554432:ℚ) (93684940664,93684940670) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (33889543/33554432:ℚ) (10158753307601,10158753307605) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (15015175/33554432:ℚ) (2795762005167,2795762005194) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw261,pw262,pw263,pw264]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw73.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010111101 : Fin 3 → ℚ := ![(19373267/16777216:ℚ), (455515/131072:ℚ), (-2874271/2097152:ℚ)]

private def mixed_010111101 : ℚ := (-430385/65536:ℚ)

private def form_010111101 : CornerBilinear := cornerBilinearOf 0 shift_010111101 mixed_010111101

private theorem check_010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010111101) (cross:=mixed_010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010111101) (ps:=profiles) box_010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw56,pw28,pw79] (by decide +kernel) (gx:=gap7Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_01011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011110 :=
  adaptiveCornerCheck_split box_01011110 true check_010111100 check_010111101

private def box_01011111 : RayRectangle := box_0101111.half false true

private def box_010111110 : RayRectangle := box_01011111.half true false

private def box_0101111100 : RayRectangle := box_010111110.half false false

private def pw265 := cornerPower qLo qHi (12535737/33554432:ℚ) (2100245213931,2100245213956) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (1001401/33554432:ℚ) (38256684239,38256684244) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (33601607/33554432:ℚ) (10022292538331,10022292538334) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (19970119/33554432:ℚ) (4393374325104,4393374325131) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw100,pw252,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_0101111100 : Fin 3 → ℚ := ![(15699289/16777216:ℚ), (849089/524288:ℚ), (-1790213/2097152:ℚ)]

private def mixed_0101111100 : ℚ := (-88181/32768:ℚ)

private def form_0101111100 : CornerBilinear := cornerBilinearOf 0 shift_0101111100 mixed_0101111100

private theorem check_0101111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101111100) (cross:=mixed_0101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101111100) (ps:=profiles) box_0101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt57 pt51 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw102,pw57,pw269] (by decide +kernel) (gx:=gap17Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0101111101 : RayRectangle := box_010111110.half false true

private def pw270 := cornerPower qLo qHi (13094017/33554432:ℚ) (2250413342674,2250413342700) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (511105/33554432:ℚ) (13174772430,13174772433) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (33043327/33554432:ℚ) (9759654519505,9759654519509) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (20460415/33554432:ℚ) (4565557982454,4565557982481) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw19,pw252,![pw270,pw271,pw272,pw273]⟩

private def shift_0101111101 : Fin 3 → ℚ := ![(16363245/16777216:ℚ), (1513045/524288:ℚ), (-1064765/1048576:ℚ)]

private def mixed_0101111101 : ℚ := (-515679/65536:ℚ)

private def form_0101111101 : CornerBilinear := cornerBilinearOf 0 shift_0101111101 mixed_0101111101

private theorem check_0101111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101111101) (cross:=mixed_0101111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101111101) (ps:=profiles) box_0101111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt59 pt54 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw101,pw57,pw29] (by decide +kernel) (gx:=gap18Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111110 :=
  adaptiveCornerCheck_split box_010111110 false check_0101111100 check_0101111101

private def box_010111111 : RayRectangle := box_01011111.half true true

private def pw274 := cornerPower qLo qHi (16662647/33554432:ℚ) (3297327252468,3297327252495) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (114569/33554432:ℚ) (1231403289,1231403292) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (33669001/33554432:ℚ) (10054171331651,10054171331654) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (16891785/33554432:ℚ) (3369483533183,3369483533211) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw274,pw275,pw276,pw277]⟩

private def shift_010111111 : Fin 3 → ℚ := ![(14389089/16777216:ℚ), (-670029/524288:ℚ), (-735739/1048576:ℚ)]

private def mixed_010111111 : ℚ := (542023/131072:ℚ)

private def form_010111111 : CornerBilinear := cornerBilinearOf 0 shift_010111111 mixed_010111111

private theorem check_010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010111111) (cross:=mixed_010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010111111) (ps:=profiles) box_010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw101,pw57,pw64] (by decide +kernel) (gx:=gap8Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_01011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011111 :=
  adaptiveCornerCheck_split box_01011111 true check_010111110 check_010111111

private theorem check_0101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_split box_0101111 false check_01011110 check_01011111

private theorem check_010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 false check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw278 := cornerPower qLo qHi (13190719/33554432:ℚ) (2276811886219,2276811886245) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (53918145/33554432:ℚ) (21206968001675,21206968001785) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw278,pw278,pw279,pw278]⟩

private def pw280 := cornerPower qLo qHi (20415473/33554432:ℚ) (4549673552773,4549673552800) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (3638257/33554432:ℚ) (295623258981,295623258991) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (46693391/33554432:ℚ) (16883048683034,16883048683096) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw280,pw281,pw282,pw281]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw283 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(13331477/16777216:ℚ), (627901/1048576:ℚ), (-927159/2097152:ℚ)]

private def mixed_0110 : ℚ := (-1929677/4194304:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt62 pt31 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw15,pw283,pw40] (by decide +kernel) (gx:=gap0Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw284 := cornerPower qLo qHi (6380223/8388608:ℚ) (6480683326029,6480683326051) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (88767/8388608:ℚ) (7396125647,7396125651) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (10396993/8388608:ℚ) (14052280127171,14052280127206) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw284,pw285,pw286,pw285]⟩

private def pw287 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_01110 : Fin 3 → ℚ := ![(13457903/16777216:ℚ), (2574817/4194304:ℚ), (-5264891/8388608:ℚ)]

private def mixed_01110 : ℚ := (-871483/1048576:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 0 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt63 pt36 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw151,pw287,pw73] (by decide +kernel) (gx:=gap2Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half false false

private def pw288 := cornerPower qLo qHi (29037885/33554432:ℚ) (7952217887118,7952217887134) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (322243/33554432:ℚ) (6342097494,6342097497) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (38070979/33554432:ℚ) (12215912867260,12215912867280) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw288,pw289,pw290,pw289]⟩

private def pw291 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_011110 : Fin 3 → ℚ := ![(1771817/2097152:ℚ), (1645725/2097152:ℚ), (-6587491/8388608:ℚ)]

private def mixed_011110 : ℚ := (-1532783/1048576:ℚ)

private def form_011110 : CornerBilinear := cornerBilinearOf 0 shift_011110 mixed_011110

private theorem check_011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011110) (cross:=mixed_011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011110) (ps:=profiles) box_011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt64 pt55 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw72,pw291,pw173] (by decide +kernel) (gx:=gap4Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_011111 : RayRectangle := box_01111.half false true

private def box_0111110 : RayRectangle := box_011111.half true false

private def box_01111100 : RayRectangle := box_0111110.half false false

private def pw292 := cornerPower qLo qHi (10854171/16777216:ℚ) (5014720842904,5014720842930) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (368411/16777216:ℚ) (23524386524,23524386528) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (18505957/16777216:ℚ) (11681703326075,11681703326090) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (3825893/16777216:ℚ) (960449552179,960449552197) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw38,pw46,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (11612397/16777216:ℚ) (5581181281120,5581181281144) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (78061/16777216:ℚ) (2011011198,2011011201) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (17747731/16777216:ℚ) (10932247280990,10932247281000) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (4116243/16777216:ℚ) (1078514382255,1078514382274) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw55,pw46,![pw296,pw297,pw298,pw299]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01111100 : Fin 3 → ℚ := ![(14390785/16777216:ℚ), (192359/131072:ℚ), (-3257301/4194304:ℚ)]

private def mixed_01111100 : ℚ := (-167229/65536:ℚ)

private def form_01111100 : CornerBilinear := cornerBilinearOf 0 shift_01111100 mixed_01111100

private theorem check_01111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111100) (cross:=mixed_01111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111100) (ps:=profiles) box_01111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt66 pt58 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw269,pw102,pw41,pw27] (by decide +kernel) (gx:=gap7Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_01111101 : RayRectangle := box_0111110.half false true

private def pw300 := cornerPower qLo qHi (24686601/33554432:ℚ) (6148123418252,6148123418275) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (479223/33554432:ℚ) (11896187395,11896187398) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (34033655/33554432:ℚ) (10227307392676,10227307392681) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (8867831/33554432:ℚ) (1213385177488,1213385177508) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw19,pw46,![pw300,pw301,pw302,pw303]⟩

private def shift_01111101 : Fin 3 → ℚ := ![(16162477/16777216:ℚ), (827641/262144:ℚ), (-1914825/2097152:ℚ)]

private def mixed_01111101 : ℚ := (-1241265/262144:ℚ)

private def form_01111101 : CornerBilinear := cornerBilinearOf 0 shift_01111101 mixed_01111101

private theorem check_01111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111101) (cross:=mixed_01111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111101) (ps:=profiles) box_01111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt67 pt61 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw101,pw28,pw108] (by decide +kernel) (gx:=gap8Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111110 :=
  adaptiveCornerCheck_split box_0111110 false check_01111100 check_01111101

private def box_0111111 : RayRectangle := box_011111.half true true

private def pw304 := cornerPower qLo qHi (15933043/16777216:ℚ) (9214319985950,9214319985958) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (844173/16777216:ℚ) (87551080468,87551080474) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (17621389/16777216:ℚ) (10809156007920,10809156007929) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw304,pw305,pw306,pw305]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw307 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_0111111 : Fin 3 → ℚ := ![(6814535/8388608:ℚ), (-1331281/2097152:ℚ), (-2985181/4194304:ℚ)]

private def mixed_0111111 : ℚ := (75029/262144:ℚ)

private def form_0111111 : CornerBilinear := cornerBilinearOf 0 shift_0111111 mixed_0111111

private theorem check_0111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111111) (cross:=mixed_0111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111111) (ps:=profiles) box_0111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt65 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw101,pw307,pw130] (by decide +kernel) (gx:=gap6Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011111 :=
  adaptiveCornerCheck_split box_011111 true check_0111110 check_0111111

private theorem check_01111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_split box_01111 false check_011110 check_011111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw308 := cornerPower qLo qHi (4333353/33554432:ℚ) (390019125899,390019125911) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (12443863/33554432:ℚ) (2075900826371,2075900826396) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (54665001/33554432:ℚ) (21674436217996,21674436218112) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw308,pw309,pw308,pw310]⟩

private def pw311 := cornerPower qLo qHi (1114873/16777216:ℚ) (136055272253,136055272260) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (7273735/16777216:ℚ) (2658998993883,2658998993910) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (24050951/16777216:ℚ) (17697328867341,17697328867412) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw311,pw311,pw312,pw313]⟩

private def gap26Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw314 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(10739609/16777216:ℚ), (2816685/4194304:ℚ), (537441/8388608:ℚ)]

private def mixed_1000 : ℚ := (322017/1048576:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw269,pw103,pw314] (by decide +kernel) (gx:=gap26Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def pw315 := cornerPower qLo qHi (3413291/8388608:ℚ) (2404616691510,2404616691536) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (781013/8388608:ℚ) (232195349641,232195349650) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (4975317/8388608:ℚ) (4369391053200,4369391053227) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (9169621/8388608:ℚ) (11515346344185,11515346344199) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw315,pw316,pw317,pw318]⟩

private def pw319 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_1001 : Fin 3 → ℚ := ![(1635411/2097152:ℚ), (-392657/2097152:ℚ), (90035/262144:ℚ)]

private def mixed_1001 : ℚ := (-2957965/2097152:ℚ)

private def form_1001 : CornerBilinear := cornerBilinearOf 0 shift_1001 mixed_1001

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001) (cross:=mixed_1001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001) (ps:=profiles) box_1001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt24 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw27,pw17,pw319] (by decide +kernel) (gx:=gap26Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def pw320 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw320,pw320,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (5248335/8388608:ℚ) (4755468391136,4755468391163) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3140273/8388608:ℚ) (2106982104753,2106982104778) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (11528881/8388608:ℚ) (16553086042577,16553086042636) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw322,pw323,pw323,pw324]⟩

private def gap27Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw325 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(2616057/4194304:ℚ), (65527/524288:ℚ), (405445/4194304:ℚ)]

private def mixed_101 : ℚ := (-2831081/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw73,pw79,pw325] (by decide +kernel) (gx:=gap23Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def pw326 := cornerPower qLo qHi (2804641/16777216:ℚ) (587129068254,587129068269) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (707489/16777216:ℚ) (66172301226,66172301231) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (13972575/16777216:ℚ) (7483161468957,7483161468975) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (16069727/16777216:ℚ) (9339919589307,9339919589314) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw38,pw19,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (3477615/16777216:ℚ) (825611572098,825611572115) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (331887/16777216:ℚ) (19936659255,19936659259) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (14348177/16777216:ℚ) (7804486288688,7804486288704) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (15396753/16777216:ℚ) (8727614487726,8727614487737) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_110000000 : Fin 3 → ℚ := ![(1635411/2097152:ℚ), (90899/1048576:ℚ), (425177/1048576:ℚ)]

private def mixed_110000000 : ℚ := (-722549/131072:ℚ)

private def form_110000000 : CornerBilinear := cornerBilinearOf 0 shift_110000000 mixed_110000000

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000) (cross:=mixed_110000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000) (ps:=profiles) box_110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt45 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw56,pw334,pw18] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_110000001 : RayRectangle := box_11000000.half true true

private def pw335 := cornerPower qLo qHi (1059125/4194304:ℚ) (1128880075147,1128880075166) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (10549/4194304:ℚ) (758527667,758527670) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (3659467/4194304:ℚ) (8055704768331,8055704768346) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw335,pw336,pw337,pw337]⟩

private def shift_110000001 : Fin 3 → ℚ := ![(6780685/8388608:ℚ), (-62231/1048576:ℚ), (-52905/1048576:ℚ)]

private def mixed_110000001 : ℚ := (-416289/131072:ℚ)

private def form_110000001 : CornerBilinear := cornerBilinearOf 0 shift_110000001 mixed_110000001

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001) (cross:=mixed_110000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001) (ps:=profiles) box_110000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt49 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw102,pw18,pw334] (by decide +kernel) (gx:=gap10Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw338 := cornerPower qLo qHi (4195601/16777216:ℚ) (1111655733922,1111655733942) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (1297/16777216:ℚ) (3040765,3040768) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (12581615/16777216:ℚ) (6337322847939,6337322847962) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16775919/16777216:ℚ) (9998774737189,9998774737192) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (732081/2097152:ℚ) (1886079366821,1886079366845) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (54351/2097152:ℚ) (30590039191,30590039195) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1627215/2097152:ℚ) (6688996281390,6688996281412) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (1889359/2097152:ℚ) (8475723004571,8475723004583) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw342,pw343,pw344,pw345]⟩

private def shift_11000001 : Fin 3 → ℚ := ![(6974927/8388608:ℚ), (-21399/65536:ℚ), (-154095/1048576:ℚ)]

private def mixed_11000001 : ℚ := (-57297/32768:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw101,pw87,pw42] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def pw346 := cornerPower qLo qHi (11674205/33554432:ℚ) (1876112645885,1876112645909) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (908707/33554432:ℚ) (32797975337,32797975341) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (30268835/33554432:ℚ) (8493101103071,8493101103083) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (26074531/33554432:ℚ) (6704921391449,6704921391470) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw346,pw347,pw348,pw349]⟩

private def shift_11000010 : Fin 3 → ℚ := ![(14806935/16777216:ℚ), (-602181/1048576:ℚ), (-1351375/2097152:ℚ)]

private def mixed_11000010 : ℚ := (123661/131072:ℚ)

private def form_11000010 : CornerBilinear := cornerBilinearOf 0 shift_11000010 mixed_11000010

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010) (cross:=mixed_11000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010) (ps:=profiles) box_11000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt54 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw101,pw42,pw87] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw350 := cornerPower qLo qHi (1767869/4194304:ℚ) (2542766603283,2542766603309) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (329283/4194304:ℚ) (177203725171,177203725179) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (3475011/4194304:ℚ) (7421687539145,7421687539163) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw350,pw351,pw352,pw352]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(7758633/8388608:ℚ), (-1914693/2097152:ℚ), (-937801/1048576:ℚ)]

private def mixed_11000011 : ℚ := (771549/262144:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt80 pt79 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw102,pw17,pw17] (by decide +kernel) (gx:=gap11Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw353 := cornerPower qLo qHi (18802861/33554432:ℚ) (3993381408269,3993381408297) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (6362963/33554432:ℚ) (716990902698,716990902714) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (23140179/33554432:ℚ) (5548987102840,5548987102865) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (31528787/33554432:ℚ) (9060213818856,9060213818865) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw353,pw354,pw355,pw356]⟩

private def gap28Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110001 : Fin 3 → ℚ := ![(1705997/2097152:ℚ), (-533829/2097152:ℚ), (-2159499/4194304:ℚ)]

private def mixed_110001 : ℚ := (602053/1048576:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 0 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt81 pt72 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw62,pw183,pw135] (by decide +kernel) (gx:=gap12Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def box_110010000 : RayRectangle := box_11001000.half true false

private def box_1100100000 : RayRectangle := box_110010000.half false false

private def pw357 := cornerPower qLo qHi (146877/524288:ℚ) (1330834852304,1330834852325) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (579/524288:ℚ) (205796546,205796549) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (508483/524288:ℚ) (9526433343292,9526433343298) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (393795/524288:ℚ) (6353157250805,6353157250827) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw100,pw13,![pw357,pw358,pw359,pw360]⟩

private def pw361 := cornerPower qLo qHi (3295993/8388608:ℚ) (2274966346477,2274966346503) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (111879/8388608:ℚ) (10673044244,10673044247) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (8238343/8388608:ℚ) (9717577118366,9717577118370) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (5354759/8388608:ℚ) (4909209960772,4909209960799) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw100,pw252,![pw361,pw362,pw363,pw364]⟩

private def shift_1100100000 : Fin 3 → ℚ := ![(16363245/16777216:ℚ), (-894181/524288:ℚ), (-1064765/1048576:ℚ)]

private def mixed_1100100000 : ℚ := (221419/32768:ℚ)

private def form_1100100000 : CornerBilinear := cornerBilinearOf 0 shift_1100100000 mixed_1100100000

private theorem check_1100100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100000) (cross:=mixed_1100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100000) (ps:=profiles) box_1100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt60 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw188,pw42,pw78] (by decide +kernel) (gx:=gap15Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1100100001 : RayRectangle := box_110010000.half false true

private def pw365 := cornerPower qLo qHi (10234697/33554432:ℚ) (1522911331458,1522911331480) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (251063/33554432:ℚ) (4269939735,4269939739) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (31708343/33554432:ℚ) (9142130495089,9142130495097) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (25416887/33554432:ℚ) (6438873351407,6438873351429) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (13335295/33554432:ℚ) (2316490983372,2316490983398) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (1344769/33554432:ℚ) (61044339538,61044339543) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (32802049/33554432:ℚ) (9646945686349,9646945686354) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (22316289/33554432:ℚ) (5239126653869,5239126653895) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw55,pw252,![pw369,pw370,pw371,pw372]⟩

private def shift_1100100001 : Fin 3 → ℚ := ![(17145837/16777216:ℚ), (-1676773/524288:ℚ), (-1184969/1048576:ℚ)]

private def mixed_1100100001 : ℚ := (341623/32768:ℚ)

private def form_1100100001 : CornerBilinear := cornerBilinearOf 0 shift_1100100001 mixed_1100100001

private theorem check_1100100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100001) (cross:=mixed_1100100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100001) (ps:=profiles) box_1100100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw101,pw42,pw78] (by decide +kernel) (gx:=gap16Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010000 :=
  adaptiveCornerCheck_split box_110010000 false check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw373 := cornerPower qLo qHi (17474217/33554432:ℚ) (3555473457063,3555473457091) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (1400151/33554432:ℚ) (65076671469,65076671475) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (32857431/33554432:ℚ) (9672773690411,9672773690416) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (18177367/33554432:ℚ) (3784887726638,3784887726666) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw373,pw374,pw375,pw376]⟩

private def shift_110010001 : Fin 3 → ℚ := ![(14389089/16777216:ℚ), (1259087/524288:ℚ), (-735739/1048576:ℚ)]

private def mixed_110010001 : ℚ := (-142573/32768:ℚ)

private def form_110010001 : CornerBilinear := cornerBilinearOf 0 shift_110010001 mixed_110010001

private theorem check_110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010001) (cross:=mixed_110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010001) (ps:=profiles) box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw101,pw57,pw165] (by decide +kernel) (gx:=gap13Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def box_110010010 : RayRectangle := box_11001001.half true false

private def pw377 := cornerPower qLo qHi (455563/1048576:ℚ) (2667853627555,2667853627582) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (68725/1048576:ℚ) (133112976196,133112976203) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (986229/1048576:ℚ) (9074127961089,9074127961098) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (724085/1048576:ℚ) (5560599364977,5560599365002) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw38,pw252,![pw377,pw378,pw379,pw380]⟩

private def shift_110010010 : Fin 3 → ℚ := ![(14576797/16777216:ℚ), (-392253/524288:ℚ), (-1200233/2097152:ℚ)]

private def mixed_110010010 : ℚ := (196787/131072:ℚ)

private def form_110010010 : CornerBilinear := cornerBilinearOf 0 shift_110010010 mixed_110010010

private theorem check_110010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010010) (cross:=mixed_110010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010010) (ps:=profiles) box_110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt86 pt80 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw102,pw42,pw78] (by decide +kernel) (gx:=gap14Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_110010011 : RayRectangle := box_11001001.half true true

private def pw381 := cornerPower qLo qHi (8773527/16777216:ℚ) (3578991414220,3578991414248) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (1712233/16777216:ℚ) (268567384950,268567384960) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (16392297/16777216:ℚ) (9638810638684,9638810638690) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (10100841/16777216:ℚ) (4474390879425,4474390879453) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw381,pw382,pw383,pw384]⟩

private def shift_110010011 : Fin 3 → ℚ := ![(5152765/4194304:ℚ), (-3703797/1048576:ℚ), (-1605827/1048576:ℚ)]

private def mixed_110010011 : ℚ := (292471/32768:ℚ)

private def form_110010011 : CornerBilinear := cornerBilinearOf 0 shift_110010011 mixed_110010011

private theorem check_110010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010011) (cross:=mixed_110010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010011) (ps:=profiles) box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw56,pw42,pw269] (by decide +kernel) (gx:=gap14Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_split box_11001001 true check_110010010 check_110010011

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw385 := cornerPower qLo qHi (19503397/33554432:ℚ) (4231750186072,4231750186100) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (5662427/33554432:ℚ) (595970201889,595970201904) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (30828251/33554432:ℚ) (8743227654567,8743227654578) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (22439643/33554432:ℚ) (5285100429359,5285100429385) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw385,pw386,pw387,pw388]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(13957011/16777216:ℚ), (-883999/2097152:ℚ), (-2190949/4194304:ℚ)]

private def mixed_1100101 : ℚ := (128101/131072:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 0 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt89 pt81 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw143,pw42,pw183] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw389 := cornerPower qLo qHi (23456133/33554432:ℚ) (5669551064541,5669551064566) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (10098299/33554432:ℚ) (1490868762456,1490868762478) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (26875515/33554432:ℚ) (7034294663727,7034294663747) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw389,pw390,pw391,pw391]⟩

private def shift_110011 : Fin 3 → ℚ := ![(13361791/16777216:ℚ), (-586389/2097152:ℚ), (-936657/2097152:ℚ)]

private def mixed_110011 : ℚ := (707173/1048576:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 0 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt90 pt82 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw269,pw151,pw334,pw18] (by decide +kernel) (gx:=gap12Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw392 := cornerPower qLo qHi (3844453/4194304:ℚ) (8710603403703,8710603403714) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (2447003/4194304:ℚ) (4256753603240,4256753603268) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (4544155/4194304:ℚ) (11353923612692,11353923612705) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw392,pw393,pw393,pw394]⟩

private def shift_1101 : Fin 3 → ℚ := ![(2616057/4194304:ℚ), (65527/524288:ℚ), (-727523/4194304:ℚ)]

private def mixed_1101 : ℚ := (40685/4194304:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 0 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt91 pt74 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw334,pw79,pw63,pw16] (by decide +kernel) (gx:=gap23Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half true false

private def box_11100000 : RayRectangle := box_1110000.half false false

private def pw395 := cornerPower qLo qHi (12360597/16777216:ℚ) (6161783912799,6161783912822) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (1270891/16777216:ℚ) (167445179441,167445179449) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (16999531/16777216:ℚ) (10210835982296,10210835982301) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (5465195/16777216:ℚ) (1690215990850,1690215990873) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw55,pw46,![pw395,pw396,pw397,pw398]⟩

private def shift_11100000 : Fin 3 → ℚ := ![(16162477/16777216:ℚ), (-329237/262144:ℚ), (-1914825/2097152:ℚ)]

private def mixed_11100000 : ℚ := (776977/262144:ℚ)

private def form_11100000 : CornerBilinear := cornerBilinearOf 0 shift_11100000 mixed_11100000

private theorem check_11100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100000) (cross:=mixed_11100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100000) (ps:=profiles) box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt68 pt87 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw102,pw57,pw103] (by decide +kernel) (gx:=gap13Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11100001 : RayRectangle := box_1110000.half false true

private def pw399 := cornerPower qLo qHi (6193589/8388608:ℚ) (6182798957350,6182798957373) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (1146443/8388608:ℚ) (426636079835,426636079847) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (8486475/8388608:ℚ) (10185542072716,10185542072720) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (3243595/8388608:ℚ) (2217911327368,2217911327393) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw38,pw46,![pw399,pw400,pw401,pw402]⟩

private def shift_11100001 : Fin 3 → ℚ := ![(3477285/4194304:ℚ), (936389/1048576:ℚ), (-768087/1048576:ℚ)]

private def mixed_11100001 : ℚ := (19675/262144:ℚ)

private def form_11100001 : CornerBilinear := cornerBilinearOf 0 shift_11100001 mixed_11100001

private theorem check_11100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100001) (cross:=mixed_11100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100001) (ps:=profiles) box_11100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt93 pt89 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw72,pw57,pw64] (by decide +kernel) (gx:=gap14Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 false check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw403 := cornerPower qLo qHi (32969531/33554432:ℚ) (9725130716670,9725130716674) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (4779205/33554432:ℚ) (455508915303,455508915315) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (34139333/33554432:ℚ) (10277686488136,10277686488141) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw403,pw404,pw405,pw404]⟩

private def shift_1110001 : Fin 3 → ℚ := ![(6814535/8388608:ℚ), (5056467/2097152:ℚ), (-2985181/4194304:ℚ)]

private def mixed_1110001 : ℚ := (-507845/262144:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 0 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw72,pw28,pw40] (by decide +kernel) (gx:=gap10Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def pw406 := cornerPower qLo qHi (26220229/33554432:ℚ) (6764399673168,6764399673189) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (7334203/33554432:ℚ) (898039779586,898039779603) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (32500027/33554432:ℚ) (9506543522340,9506543522346) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (15722811/33554432:ℚ) (3007454909061,3007454909088) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw13,pw46,![pw406,pw407,pw408,pw409]⟩

private def shift_1110010 : Fin 3 → ℚ := ![(16662049/16777216:ℚ), (-880131/2097152:ℚ), (-885867/1048576:ℚ)]

private def mixed_1110010 : ℚ := (255235/262144:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 0 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt94 pt90 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw62,pw57,pw165] (by decide +kernel) (gx:=gap11Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw410 := cornerPower qLo qHi (33037203/33554432:ℚ) (9756787825705,9756787825710) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (8905837/33554432:ℚ) (1221637879595,1221637879615) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (34071661/33554432:ℚ) (10245415192156,10245415192160) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw410,pw411,pw412,pw411]⟩

private def shift_1110011 : Fin 3 → ℚ := ![(22168861/16777216:ℚ), (-870831/524288:ℚ), (-5253/4096:ℚ)]

private def mixed_1110011 : ℚ := (1378201/524288:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 0 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw130,pw57,pw27] (by decide +kernel) (gx:=gap11Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw413 := cornerPower qLo qHi (28502865/33554432:ℚ) (7721245774388,7721245774404) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (13440175/33554432:ℚ) (2345433510162,2345433510188) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (30217391/33554432:ℚ) (8470234148962,8470234148974) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (21828783/33554432:ℚ) (5058889793682,5058889793709) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw3,pw46,![pw413,pw414,pw415,pw416]⟩

private def shift_111010 : Fin 3 → ℚ := ![(18000419/16777216:ℚ), (-387329/524288:ℚ), (-1048157/1048576:ℚ)]

private def mixed_111010 : ℚ := (417525/262144:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 0 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt96 pt91 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw40,pw18,pw63] (by decide +kernel) (gx:=gap12Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw417 := cornerPower qLo qHi (4357243/4194304:ℚ) (10622680105278,10622680105285) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (1934213/4194304:ℚ) (2932283583357,2932283583384) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (4031365/4194304:ℚ) (9391312848204,9391312848211) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw417,pw418,pw419,pw418]⟩

private def shift_111011 : Fin 3 → ℚ := ![(7338115/8388608:ℚ), (525983/4194304:ℚ), (-3084565/4194304:ℚ)]

private def mixed_111011 : ℚ := (461895/1048576:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw27,pw57,pw15] (by decide +kernel) (gx:=gap12Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw420 := cornerPower qLo qHi (35581823/33554432:ℚ) (10974434617054,10974434617064) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (23138433/33554432:ℚ) (5548323511594,5548323511619) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (31527041/33554432:ℚ) (9059418598697,9059418598706) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw0,pw46,![pw420,pw421,pw421,pw422]⟩

private def shift_11110 : Fin 3 → ℚ := ![(348597/524288:ℚ), (648051/8388608:ℚ), (-1072961/4194304:ℚ)]

private def mixed_11110 : ℚ := (220533/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 0 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt98 pt92 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw269,pw17,pw135] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw423 := cornerPower qLo qHi (2523427/2097152:ℚ) (13408151628179,13408151628208) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (1670877/2097152:ℚ) (6975692006128,6975692006147) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw423,pw424,pw424,pw424]⟩

private def shift_11111 : Fin 3 → ℚ := ![(4776189/4194304:ℚ), (-211035/524288:ℚ), (-3722845/4194304:ℚ)]

private def mixed_11111 : ℚ := (781035/1048576:ℚ)

private def form_11111 : CornerBilinear := cornerBilinearOf 0 shift_11111 mixed_11111

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111) (cross:=mixed_11111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111) (ps:=profiles) box_11111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw63,pw18,pw18] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)], ![(309/800:ℚ), (309/800:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(317/800:ℚ), (317/800:ℚ), (79/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (133/400:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (141/400:ℚ), (79/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(314103327/1000000000:ℚ), (38695839/125000000:ℚ), (376329961/1000000000:ℚ)], ![(62324121/200000000:ℚ), (309353847/1000000000:ℚ), (94756387/250000000:ℚ)], ![(232671309/1000000000:ℚ), (77480999/200000000:ℚ), (23745231/62500000:ℚ)], ![(118511039/500000000:ℚ), (47721421/125000000:ℚ), (190603277/500000000:ℚ)], ![(3449207/15625000:ℚ), (49174327/125000000:ℚ), (48232017/125000000:ℚ)], ![(205458353/1000000000:ℚ), (198839289/500000000:ℚ), (396863069/1000000000:ℚ)], ![(288625631/1000000000:ℚ), (70726397/250000000:ℚ), (428468781/1000000000:ℚ)], ![(281464849/1000000000:ℚ), (282196833/1000000000:ℚ), (218169159/500000000:ℚ)], ![(111195039/500000000:ℚ), (69365723/200000000:ℚ), (430781307/1000000000:ℚ)], ![(102830287/500000000:ℚ), (356727639/1000000000:ℚ), (437611787/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip011Chart0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip111110Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)],![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)],![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)],![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)],![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)]⟩,
  ⟨![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)],![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)]⟩,
  ⟨![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)],![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)],![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)],![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)],![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (11320379/33554432:ℚ) (1786790974396,1786790974420) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (22234053/33554432:ℚ) (5208559900288,5208559900314) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (44874811/33554432:ℚ) (15852795594658,15852795594710) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1056301/16777216:ℚ) (124901452579,124901452586) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32498131/16777216:ℚ) (28516993567085,28516993567289) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (21756099/33554432:ℚ) (5032217513026,5032217513052) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (11798333/33554432:ℚ) (1907827803204,1907827803228) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (45352765/33554432:ℚ) (16121241718285,16121241718340) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(2889839/4194304:ℚ), (1207407/16777216:ℚ), (238977/16777216:ℚ)]

private def mixed_0 : ℚ := (-509211/2097152:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def pw17 := cornerPower qLo qHi (2236753/4194304:ℚ) (3691805948596,3691805948624) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (4054703/4194304:ℚ) (9477628778430,9477628778436) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (4333905/4194304:ℚ) (10532642578456,10532642578462) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw12,pw12,pw12,pw12]⟩

private def pw20 := cornerPower qLo qHi (24159181/33554432:ℚ) (5941239649690,5941239649714) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (26172467/33554432:ℚ) (6744880439014,6744880439035) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (9395251/33554432:ℚ) (1329740653506,1329740653527) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (7381965/33554432:ℚ) (907326659240,907326659258) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw25 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(11320379/16777216:ℚ), (1006643/8388608:ℚ), (0:ℚ)]

private def mixed_100 : ℚ := (-6315/65536:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw26,pw27,pw28] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw29 := cornerPower qLo qHi (20497839/33554432:ℚ) (4578800813442,4578800813469) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (21445201/33554432:ℚ) (4918718340797,4918718340823) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (13056593/33554432:ℚ) (2240227540206,2240227540232) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (12109231/33554432:ℚ) (1988120824022,1988120824047) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw29,pw30,pw31,pw32]⟩

private def pw33 := cornerPower qLo qHi (25758281/33554432:ℚ) (6576487174231,6576487174252) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (16184759/33554432:ℚ) (3148702878755,3148702878782) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (41350583/33554432:ℚ) (13925359445600,13925359445634) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw33,pw34,pw35,pw34]⟩

private def gap3Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw36.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw36 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(11798333/16777216:ℚ), (473681/4194304:ℚ), (0:ℚ)]

private def mixed_1010 : ℚ := (-281559/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw13,pw38,pw39] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw40 := cornerPower qLo qHi (23180869/33554432:ℚ) (5564460188503,5564460188528) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (18762171/33554432:ℚ) (3979693140691,3979693140718) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (27150779/33554432:ℚ) (7148827334108,7148827334127) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (1984955/33554432:ℚ) (113153313422,113153313428) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw24,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (13547433/16777216:ℚ) (7125507655488,7125507655508) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (11618391/16777216:ℚ) (5585748013274,5585748013299) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (3229783/16777216:ℚ) (734320323411,734320323427) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw44,pw45,pw45,pw46]⟩

private def pw47 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw47.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(5958233/8388608:ℚ), (266481/2097152:ℚ), (-59281/16777216:ℚ)]

private def mixed_10110 : ℚ := (-252655/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw37,pw48,pw49] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw50 := cornerPower qLo qHi (7403705/8388608:ℚ) (8204089226904,8204089226918) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (5179207/8388608:ℚ) (4656575435622,4656575435649) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (9373511/8388608:ℚ) (11923804179207,11923804179224) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw50,pw51,pw52,pw51]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw39.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(2876869/4194304:ℚ), (222849/4194304:ℚ), (72607/8388608:ℚ)]

private def mixed_10111 : ℚ := (28729/1048576:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw55,pw56] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw57 := cornerPower qLo qHi (6114183/8388608:ℚ) (6057634633087,6057634633111) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (10663033/8388608:ℚ) (14626438685211,14626438685252) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw57,pw58,pw57,pw57]⟩

private def pw59 := cornerPower qLo qHi (5035919/8388608:ℚ) (4454045149507,4454045149534) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (7546993/8388608:ℚ) (8457167577485,8457167577498) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (841615/8388608:ℚ) (261392907548,261392907558) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw59,pw60,pw61,pw59]⟩

private def pw62 := cornerPower qLo qHi (13405623/16777216:ℚ) (7007651835107,7007651835126) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (20148809/16777216:ℚ) (13367532539787,13367532539816) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (5017015/16777216:ℚ) (1475858031594,1475858031616) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw62,pw63,pw64,pw64]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw39.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(3121909/4194304:ℚ), (101011/524288:ℚ), (36135/524288:ℚ)]

private def mixed_1100 : ℚ := (-52431/2097152:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 2 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw65,pw25,pw66] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw67 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (5874693/8388608:ℚ) (5685894714172,5685894714197) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8805371/8388608:ℚ) (10798806465941,10798806465949) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (1680389/8388608:ℚ) (782081969417,782081969434) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (3777541/8388608:ℚ) (2823846346151,2823846346178) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw67,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (6972013/8388608:ℚ) (7458942320323,7458942320341) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (7708051/8388608:ℚ) (8745004644606,8745004644617) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1416595/8388608:ℚ) (596629765055,596629765070) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (680557/8388608:ℚ) (186673493105,186673493113) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw67,![pw72,pw73,pw74,pw75]⟩

private def gap8Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw39.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(5120653/8388608:ℚ), (465433/4194304:ℚ), (75777/16777216:ℚ)]

private def mixed_11010 : ℚ := (-373775/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 2 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt6 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw66,pw77,pw56] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw78 := cornerPower qLo qHi (31631049/33554432:ℚ) (9106834226971,9106834226980) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (35477815/33554432:ℚ) (10923634104811,10923634104820) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1923383/33554432:ℚ) (107640878746,107640878752) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw78,pw79,pw80,pw80]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw25.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw25 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_11011 : Fin 3 → ℚ := ![(5290897/8388608:ℚ), (451307/4194304:ℚ), (118155/16777216:ℚ)]

private def mixed_11011 : ℚ := (-430523/2097152:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 2 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt14 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw81,pw82,pw83] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def pw84 := cornerPower qLo qHi (12733063/16777216:ℚ) (6458654963481,6458654963503) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (12432761/16777216:ℚ) (6218898490034,6218898490057) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (8238457/16777216:ℚ) (3239263415979,3239263416007) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (150151/16777216:ℚ) (5671435710,5671435713) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw24,pw12,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (29764903/33554432:ℚ) (8270084765341,8270084765354) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (28955353/33554432:ℚ) (7916424455974,7916424455989) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (12178137/33554432:ℚ) (2006081549775,2006081549799) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (3789529/33554432:ℚ) (315340344079,315340344089) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw24,pw67,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(4027171/4194304:ℚ), (465433/4194304:ℚ), (75777/16777216:ℚ)]

private def mixed_111000 : ℚ := (-284953/524288:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 2 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw92,pw39,pw47] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw93 := cornerPower qLo qHi (28938375/33554432:ℚ) (7909068633554,7909068633569) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (29781881/33554432:ℚ) (8277562730764,8277562730777) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8810361/33554432:ℚ) (1200945281695,1200945281715) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (421753/33554432:ℚ) (9715718258,9715718261) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw36,pw67,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (32657467/33554432:ℚ) (9579638490787,9579638490793) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (34451397/33554432:ℚ) (10426986929288,10426986929294) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (5091269/33554432:ℚ) (503542822994,503542823007) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw36,pw0,![pw97,pw98,pw99,pw99]⟩

private def pw100 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap11Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_1110010 : Fin 3 → ℚ := ![(487557/1048576:ℚ), (451307/4194304:ℚ), (118155/16777216:ℚ)]

private def mixed_1110010 : ℚ := (23905/524288:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 2 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw66,pw77,pw102] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw103 := cornerPower qLo qHi (8343987/8388608:ℚ) (9915823338044,9915823338047) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (8433229/8388608:ℚ) (10084438991021,10084438991025) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (2141773/8388608:ℚ) (1148813798913,1148813798933) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw103,pw104,pw105,pw105]⟩

private def pw106 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw106.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1110011 : Fin 3 → ℚ := ![(946483/2097152:ℚ), (367165/4194304:ℚ), (73393/8388608:ℚ)]

private def mixed_1110011 : ℚ := (108047/524288:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 2 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt19 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw107,pw49,pw77] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw108 := cornerPower qLo qHi (30853139/33554432:ℚ) (8754417766056,8754417766067) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (27867117/33554432:ℚ) (7450069623297,7450069623315) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (19478509/33554432:ℚ) (4223194465357,4223194465385) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (11089901/33554432:ℚ) (1729477068496,1729477068519) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw12,pw67,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_111010 : Fin 3 → ℚ := ![(371139/1048576:ℚ), (-644977/4194304:ℚ), (327299/2097152:ℚ)]

private def mixed_111010 : ℚ := (67563/131072:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 2 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt10 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw112,pw54,pw113] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw114 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (31643945/33554432:ℚ) (9112719676416,9112719676425) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (31270615/33554432:ℚ) (8942908754735,8942908754745) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (10299095/33554432:ℚ) (1538126922142,1538126922164) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (6104791/33554432:ℚ) (671432552105,671432552120) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw24,pw114,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (32675815/33554432:ℚ) (9588170389691,9588170389696) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (30238745/33554432:ℚ) (8479723279655,8479723279668) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (17655833/33554432:ℚ) (3614220920934,3614220920962) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (13461529/33554432:ℚ) (2351342566865,2351342566890) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw12,pw114,![pw119,pw120,pw121,pw122]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw25.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw25 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1110110 : Fin 3 → ℚ := ![(2703/4096:ℚ), (10109/131072:ℚ), (-287003/16777216:ℚ)]

private def mixed_1110110 : ℚ := (28183/262144:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 2 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt24 pt23 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw92,pw123,pw124] (by decide +kernel) (gx:=gap5Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw125 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (32188195/33554432:ℚ) (9362379634342,9362379634350) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (30726365/33554432:ℚ) (8697472902806,8697472902817) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (13949149/33554432:ℚ) (2487762070960,2487762070986) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (9754845/33554432:ℚ) (1411304845312,1411304845333) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw125,pw114,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (16704025/16777216:ℚ) (9930943916072,9930943916076) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (16850407/16777216:ℚ) (10069232534465,10069232534468) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (6364647/16777216:ℚ) (2151875048069,2151875048095) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw125,pw0,![pw130,pw131,pw132,pw132]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw47.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw112.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_11101110 : Fin 3 → ℚ := ![(-1016067/1048576:ℚ), (-659147/2097152:ℚ), (689483/2097152:ℚ)]

private def mixed_11101110 : ℚ := (128037/65536:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 2 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt22 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw107,pw133,pw124] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw134 := cornerPower qLo qHi (4179793/4194304:ℚ) (9945220692811,9945220692814) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (4208815/4194304:ℚ) (10054890281418,10054890281421) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (2111663/4194304:ℚ) (3369963792701,3369963792729) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw134,pw135,pw136,pw136]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw49.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_11101111 : Fin 3 → ℚ := ![(-795875/1048576:ℚ), (-494681/2097152:ℚ), (524339/2097152:ℚ)]

private def mixed_11101111 : ℚ := (228663/131072:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 2 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw107,pw137,pw137] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw138 := cornerPower qLo qHi (32450817/33554432:ℚ) (9483739111295,9483739111302) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (26269439/33554432:ℚ) (6784532437274,6784532437295) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (34658047/33554432:ℚ) (10526290992396,10526290992403) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw67,![pw138,pw139,pw140,pw139]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(2012051/4194304:ℚ), (-486245/4194304:ℚ), (781701/8388608:ℚ)]

private def mixed_11110 : ℚ := (230569/524288:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt23 pt11 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw76,pw141,pw48] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw142 := cornerPower qLo qHi (8020959/8388608:ℚ) (9314314925506,9314314925513) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (6659105/8388608:ℚ) (6935366412986,6935366413006) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (4561953/8388608:ℚ) (3808162363648,3808162363676) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw142,pw143,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (16400317/16777216:ℚ) (9646286119510,9646286119516) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (15056963/16777216:ℚ) (8424312703317,8424312703330) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (12959811/16777216:ℚ) (6641895803871,6641895803892) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (10862659/16777216:ℚ) (5020937741381,5020937741407) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw67,pw114,![pw145,pw146,pw147,pw148]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(-3671661/4194304:ℚ), (-15135/16384:ℚ), (12592063/16777216:ℚ)]

private def mixed_1111100 : ℚ := (552939/262144:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw53,pw48,pw13] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw149 := cornerPower qLo qHi (16621671/16777216:ℚ) (9853453862755,9853453862759) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (14835609/16777216:ℚ) (8228866056963,8228866056977) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16932761/16777216:ℚ) (10147343069053,10147343069057) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw114,![pw149,pw150,pw151,pw150]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(4281685/4194304:ℚ), (1607535/2097152:ℚ), (-11267975/16777216:ℚ)]

private def mixed_1111101 : ℚ := (-75727/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw53,pw66,pw53] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def pw152 := cornerPower qLo qHi (33836557/33554432:ℚ) (10133590671284,10133590671288) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33272307/33554432:ℚ) (9867064767112,9867064767116) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (24883699/33554432:ℚ) (6226105413697,6226105413720) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw67,pw0,![pw152,pw153,pw154,pw154]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(5983243/4194304:ℚ), (1881411/2097152:ℚ), (-7069387/8388608:ℚ)]

private def mixed_1111110 : ℚ := (-136697/262144:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 2 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw107,pw37,pw25] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw155 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (33241933/33554432:ℚ) (9852791938325,9852791938329) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (31769779/33554432:ℚ) (9170221143737,9170221143746) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (25478323/33554432:ℚ) (6463558529709,6463558529731) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (23381171/33554432:ℚ) (5640860037302,5640860037327) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw67,pw155,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (8447597/8388608:ℚ) (10111684157696,10111684157700) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (7805331/8388608:ℚ) (8920576699932,8920576699942) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (8329619/8388608:ℚ) (9888774311681,9888774311685) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw155,![pw160,pw161,pw162,pw161]⟩

private def pw163 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw112.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111110 : Fin 3 → ℚ := ![(2616027/2097152:ℚ), (462259/524288:ℚ), (-6479241/8388608:ℚ)]

private def mixed_11111110 : ℚ := (-105747/262144:ℚ)

private def form_11111110 : CornerBilinear := cornerBilinearOf 2 shift_11111110 mixed_11111110

private theorem check_11111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111110) (cross:=mixed_11111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111110) (ps:=profiles) box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw26,pw107,pw92] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def pw164 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw164,pw165,pw165,pw165]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw92.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111111 : Fin 3 → ℚ := ![(8391249/4194304:ℚ), (175379/131072:ℚ), (-78657/65536:ℚ)]

private def mixed_11111111 : ℚ := (-39545/32768:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 2 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt33 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw101,pw101,pw26] (by decide +kernel) (gx:=gap10Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)], ![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)], ![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)], ![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)], ![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)], ![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)], ![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)], ![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)], ![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)], ![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip111110Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)], ![(309/800:ℚ), (309/800:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(317/800:ℚ), (317/800:ℚ), (79/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (133/400:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (141/400:ℚ), (79/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(314103327/1000000000:ℚ), (38695839/125000000:ℚ), (376329961/1000000000:ℚ)], ![(62324121/200000000:ℚ), (309353847/1000000000:ℚ), (94756387/250000000:ℚ)], ![(232671309/1000000000:ℚ), (77480999/200000000:ℚ), (23745231/62500000:ℚ)], ![(118511039/500000000:ℚ), (47721421/125000000:ℚ), (190603277/500000000:ℚ)], ![(3449207/15625000:ℚ), (49174327/125000000:ℚ), (48232017/125000000:ℚ)], ![(205458353/1000000000:ℚ), (198839289/500000000:ℚ), (396863069/1000000000:ℚ)], ![(288625631/1000000000:ℚ), (70726397/250000000:ℚ), (428468781/1000000000:ℚ)], ![(281464849/1000000000:ℚ), (282196833/1000000000:ℚ), (218169159/500000000:ℚ)], ![(111195039/500000000:ℚ), (69365723/200000000:ℚ), (430781307/1000000000:ℚ)], ![(102830287/500000000:ℚ), (356727639/1000000000:ℚ), (437611787/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)], ![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)], ![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)], ![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)], ![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)], ![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)], ![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)], ![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)], ![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)], ![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip011Chart0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111110Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

