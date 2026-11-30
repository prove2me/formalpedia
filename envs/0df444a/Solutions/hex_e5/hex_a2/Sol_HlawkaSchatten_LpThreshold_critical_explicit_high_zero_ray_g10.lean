-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:00:47.047761+00:00
-- url     : https://prove2.me/submissions/4224fb45-03ab-48dd-bf44-ee0d2293ad9a

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

private theorem rpow_three_halves_le_of_cube_le_sq {z bound : ℝ}
    (hz : 0 ≤ z) (hbound : 0 ≤ bound) (h : z ^ 3 ≤ bound ^ 2) :
    z ^ (3 / 2 : ℝ) ≤ bound := by
  have hpow : (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = z ^ (3 : ℕ) := by
    calc
      (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
          (z ^ (3 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = z ^ (3 : ℝ) := by rw [← Real.rpow_mul hz]; norm_num
      _ = z ^ (3 : ℕ) := Real.rpow_natCast z 3
  exact (sq_le_sq₀ (Real.rpow_nonneg hz _) hbound).mp (hpow.symm ▸ h)

theorem moment_omitted_residual_nonpos_of_power_bounds {q cap budget : ℝ}
    (x beta lower upper : Fin 3 → ℝ)
    (hq : 3 / 2 ≤ q) (hq' : q ≤ 2)
    (hunit : ∀ j, |x j| ≤ 1) (hnonneg : ∀ j, 0 ≤ lower j)
    (hlower : ∀ j, lower j ≤ |x j|) (hupper : ∀ j, |x j| ≤ upper j)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))
    (hbound : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw (by linarith only [hq])).trans
    rcases hcap with ⟨hunit', hcube⟩ | ⟨hone, hsquare⟩
    · exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hunit' (by norm_num) hq).trans
        (rpow_three_halves_le_of_cube_le_sq hcap₀ hbudget hcube)
    · exact (Real.rpow_le_rpow_of_exponent_le hone hq').trans
        (by simpa only [Real.rpow_two] using hsquare)
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      unfold moment
      have hl := (sq_le_sq₀ (hnonneg j) (abs_nonneg _)).mpr (hlower j)
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by linarith only [hq]) hq'
      exact hl.trans (by simpa only [Real.rpow_two] using hr)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      unfold moment
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith only [hq] : (1 : ℝ) ≤ q)
      exact (by simpa only [Real.rpow_one] using hr : |x j| ^ q ≤ |x j|).trans (hupper j)
  exact sub_nonpos.mpr (hmoment.trans (hbound.trans hsum))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private def monotoneRayBounds (r : RayRectangle) (main : Fin 3) : Fin 3 → RatInterval :=
  let unit : RatInterval := ⟨1, 1⟩
  ![![unit, r.horizontal, r.vertical], ![r.horizontal, unit, r.vertical],
    ![r.horizontal, r.vertical, unit]] main

private def minimumMagnitude (r : RatInterval) : ℚ := max 0 (max r.lo (-r.hi))

private def maximumMagnitude (r : RatInterval) : ℚ := max (-r.lo) r.hi

private theorem magnitude_contains {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    0 ≤ (minimumMagnitude r : ℝ) ∧ (minimumMagnitude r : ℝ) ≤ |x| ∧
      |x| ≤ (maximumMagnitude r : ℝ) := by
  unfold minimumMagnitude maximumMagnitude
  push_cast
  refine ⟨le_max_left _ _, max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _))
    ((neg_le_neg hx.2).trans (neg_le_abs _))), abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hx.1, le_max_left (-(r.lo : ℝ)) (r.hi : ℝ)]
  · exact hx.2.trans (le_max_right _ _)

private def omittedRayBounds (r : Fin 3 → RatInterval) : RatInterval :=
  ⟨(r 2).lo - (r 0).hi - (r 1).hi, (r 2).hi - (r 0).lo - (r 1).lo⟩

private def monotoneBudget (p : RayProfile) (r : Fin 3 → RatInterval) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * minimumMagnitude (r j) ^ 2
    else p.omittedBeta j * maximumMagnitude (r j)

def OmittedMonotoneValid (r : RayRectangle) (main : Fin 3) (p : RayProfile) : Prop :=
  let ranges := monotoneRayBounds r main
  let cap := maximumMagnitude (omittedRayBounds ranges)
  let budget := monotoneBudget p ranges
  (∀ j, maximumMagnitude (ranges j) ≤ 1) ∧ 0 ≤ budget ∧
    ((cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))

instance (r : RayRectangle) (main : Fin 3) (p : RayProfile) :
    Decidable (OmittedMonotoneValid r main p) := by
  unfold OmittedMonotoneValid
  infer_instance

theorem omitted_residual_nonpos_of_monotone_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} (hq : 3 / 2 ≤ q) (hq' : q ≤ 2) (valid : OmittedMonotoneValid r main p)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  change moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have hcontains (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have hargs : ((omittedRayBounds ranges).Contains (z 2 - z 0 - z 1)) := by
    have h₀ := hcontains 0
    have h₁ := hcontains 1
    have h₂ := hcontains 2
    change ((ranges 2).lo - (ranges 0).hi - (ranges 1).hi : ℚ) ≤
      z 2 - z 0 - z 1 ∧ z 2 - z 0 - z 1 ≤
        ((ranges 2).hi - (ranges 0).lo - (ranges 1).lo : ℚ)
    push_cast
    exact ⟨by linarith only [h₂.1, h₀.2, h₁.2], by linarith only [h₂.2, h₀.1, h₁.1]⟩
  have hbudget : (monotoneBudget p ranges : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then
        (p.omittedBeta j : ℝ) * (minimumMagnitude (ranges j) : ℝ) ^ 2
      else (p.omittedBeta j : ℝ) * (maximumMagnitude (ranges j) : ℝ) := by
    unfold monotoneBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_power_bounds z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    hq hq'
    (fun j => (magnitude_contains (hcontains j)).2.2.trans (by exact_mod_cast valid.1 j))
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.2.1)
    (by exact_mod_cast valid.2.2) hbudget.le


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem rpow_ratio_pow {z : ℝ} {m n : ℕ} (hz : 0 ≤ z) (hn : n ≠ 0) :
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n = z ^ m := by
  have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n =
        (z ^ ((m : ℝ) / (n : ℝ))) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ = z ^ (m : ℝ) := by rw [← Real.rpow_mul hz, div_mul_cancel₀ _ hcast]
    _ = z ^ m := Real.rpow_natCast z m

theorem rpow_ratio_le_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    z ^ ((m : ℝ) / (n : ℝ)) ≤ bound ↔ z ^ m ≤ bound ^ n := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hz _) hb hn, rpow_ratio_pow hz hn]

theorem le_rpow_ratio_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    bound ≤ z ^ ((m : ℝ) / (n : ℝ)) ↔ bound ^ n ≤ z ^ m := by
  rw [← pow_le_pow_iff_left₀ hb (Real.rpow_nonneg hz _) hn, rpow_ratio_pow hz hn]

theorem moment_omitted_residual_nonpos_of_rational_powers {q cap budget : ℝ}
    (x beta lo hi lower upper : Fin 3 → ℝ)
    (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, hi j ≤ 1)
    (hLower : ∀ j, lo j ≤ |x j|) (hUpper : ∀ j, |x j| ≤ hi j)
    (hLowerPower : ∀ j, 0 ≤ lower j ∧ lower j ^ 5 ≤ lo j ^ 8)
    (hUpperPower : ∀ j, 0 ≤ upper j ∧ hi j ^ 19 ≤ upper j ^ 12)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))
    (hbudgetLower : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw hq₀).trans
    rcases hcap with ⟨hcap₁, hproof⟩ | ⟨hcap₁, hproof⟩
    · have hratio : cap ^ (19 / 12 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hcap₁ (by norm_num) hq).trans hratio
    · have hratio : cap ^ (8 / 5 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=8) (n:=5) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_le hcap₁ hq').trans hratio
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      have hratio : lower j ≤ lo j ^ (8 / 5 : ℝ) := by
        exact (le_rpow_ratio_iff (m:=8) (n:=5) (hlo j) (hLowerPower j).1 (by decide)).mpr
          (hLowerPower j).2
      have hbase := Real.rpow_le_rpow (hlo j) (hLower j) (by norm_num : 0 ≤ (8 / 5 : ℝ))
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) hq₀ hq'
      exact hratio.trans (hbase.trans hexponent)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      have hratio : hi j ^ (19 / 12 : ℝ) ≤ upper j := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) ((abs_nonneg _).trans (hUpper j))
          (hUpperPower j).1 (by decide)).mpr (hUpperPower j).2
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) (by norm_num) hq
      have hbase := Real.rpow_le_rpow (abs_nonneg (x j)) (hUpper j)
        (by norm_num : 0 ≤ (19 / 12 : ℝ))
      exact hexponent.trans (hbase.trans hratio)
  exact sub_nonpos.mpr (hmoment.trans (hbudgetLower.trans hsum))


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def pairedMomentResidual (q C t a b c : ℝ) : ℝ :=
  (1-C)*moment q c+moment q (a+b-c)-
    (1-C*t)*moment q a-(1-C*(1-t))*moment q b

theorem pairedMomentResidual_neg (q C t a b c : ℝ) :
    pairedMomentResidual q C t (-a) (-b) (-c)=pairedMomentResidual q C t a b c := by
  unfold pairedMomentResidual
  rw [show -a + -b - -c= -(a+b-c) by ring]
  simp only [moment,abs_neg]

/-- Two complementary interpolation points give one joint Jensen gap. -/
theorem pairedMomentResidual_le_jensen {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b) :
    pairedMomentResidual q C t a b c ≤
      C*(t-θ)*(moment q a-moment q b)-
        q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
  have H₀ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb hθ hθ₁
  have H₁ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb
    (sub_nonneg.mpr hθ₁) (sub_le_self 1 hθ)
  simp only [Real.one_rpow,mul_one,sub_sub_cancel] at H₀ H₁
  change q*(q-1)/2*θ*(1-θ)*(b-a)^2≤
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) at H₀
  rw [←hc] at H₀
  rw [show (1-θ)*a+θ*b=a+b-c by rw [hc]; ring] at H₁
  have H := add_le_add (mul_le_mul_of_nonneg_left H₀ (sub_nonneg.mpr hC)) H₁
  unfold pairedMomentResidual
  linarith only [H]

theorem pairedMomentResidual_nonpos_of_convex_wedge {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC₀ : 0≤C) (hC₁ : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b)
    (hw : (t≤θ ∧ |b|≤|a|) ∨ (θ≤t ∧ |a|≤|b|)) :
    pairedMomentResidual q C t a b c≤0 := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have gap : 0≤q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
    have hC₂ : 0≤2-C := by linarith only [hC₁]
    positivity
  have mismatch : C*(t-θ)*(moment q a-moment q b)≤0 := by
    rcases hw with ⟨ht,hm⟩ | ⟨ht,hm⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC₀ (sub_nonpos.mpr ht))
        (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hm hq₀))
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₀ (sub_nonneg.mpr ht))
        (sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg a) hm hq₀))
  exact (pairedMomentResidual_le_jensen hq hq₂ hC₁ ha hb hθ hθ₁ hc).trans
    (sub_nonpos.mpr (mismatch.trans gap))

private theorem moment_abs_difference_le_sub {q a b : ℝ} (hq : 1<q)
    (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*|a-b| := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have bound (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : ‖q*signedMoment q z‖≤q := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hq₀]
    refine mul_le_of_le_one_right hq₀ ?_
    unfold signedMoment
    split
    · rename_i h
      rw [abs_of_nonneg (Real.rpow_nonneg h _)]
      exact Real.rpow_le_one h hz.2 (sub_nonneg.mpr hq.le)
    · rename_i h
      have hneg : 0≤-z := neg_nonneg.mpr (le_of_not_ge h)
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg hneg _)]
      exact Real.rpow_le_one hneg (neg_le.mp hz.1) (sub_nonneg.mpr hq.le)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_moment hq z).hasDerivWithinAt) bound (convex_Icc (-1:ℝ) 1)
    (abs_le.mp hb) (abs_le.mp ha)

theorem moment_abs_difference_le {q a b : ℝ} (hq : 1<q) (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*min |a-b| |a+b| := by
  rw [mul_min_of_nonneg _ _ (zero_lt_one.trans hq).le]
  refine le_min (moment_abs_difference_le_sub hq ha hb) ?_
  simpa only [moment,abs_neg,sub_neg_eq_add] using
    (moment_abs_difference_le_sub hq ha (show |-b|≤1 by simpa only [abs_neg] using hb))

private theorem capped_product_le {C Cmax q δ s m g : ℝ} (hC : 0≤C) (hCmax : C≤Cmax)
    (hq : 0≤q) (hm : 0≤m) (hm' : m≤q*δ) (hg : 0≤g) (hs : Cmax*s*δ≤g) :
    C*s*m≤q*g := by
  by_cases hsign : 0≤s
  · calc
      _ ≤ (Cmax*s)*m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax hsign) hm
      _ ≤ (Cmax*s)*(q*δ) :=
        mul_le_mul_of_nonneg_left hm' (mul_nonneg (hC.trans hCmax) hsign)
      _ = q*(Cmax*s*δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hq
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hC (le_of_not_ge hsign)) hm).trans (mul_nonneg hq hg)

/-- Certify the fixed center with rational data for the two possible signs of the mismatch. -/
theorem pairedMomentResidual_nonpos_of_order {q C Cmax t tLo tHi a b c κ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : 0≤C) (hCmax : C≤Cmax) (hC₁ : Cmax≤1)
    (ha : |a|≤1) (hb : |b|≤1) (hbc : b≤c) (hca : c≤a)
    (htLo : tLo≤t) (htHi : t≤tHi) (hκ : 0≤κ) (hκq : κ≤q-1)
    (hFirst : 0<a+b →
      Cmax*(tHi*(a-b)-(c-b))≤(2-Cmax)*κ/2*(c-b)*(a-c))
    (hSecond : a+b<0 →
      Cmax*((c-b)-tLo*(a-b))≤(2-Cmax)*κ/2*(c-b)*(a-c)) :
    pairedMomentResidual q C t a b c≤0 := by
  rcases (hbc.trans hca).eq_or_lt with hab | hab
  · have hc := le_antisymm hca (hab ▸ hbc)
    subst a
    subst c
    rw [pairedMomentResidual,add_sub_cancel_right]
    ring_nf <;> exact le_rfl
  let δ := a-b
  let θ := (c-b)/δ
  let g := (2-Cmax)*κ/2*(c-b)*(a-c)
  have hδ : 0<δ := sub_pos.mpr hab
  have hθ : 0≤θ := div_nonneg (sub_nonneg.mpr hbc) hδ.le
  have hθ₁ : θ≤1 := (div_le_one hδ).mpr (sub_le_sub_right hca b)
  have hθδ : θ*δ=c-b := div_mul_cancel₀ _ hδ.ne'
  have hc : c=θ*a+(1-θ)*b := by
    calc
      c = b+(c-b) := by ring
      _ = b+θ*δ := by rw [hθδ]
      _ = _ := by dsimp only [δ]; ring
  have hv : (1-θ)*δ=a-c := by
    calc
      _ = δ-θ*δ := by ring
      _ = _ := by rw [hθδ]; dsimp only [δ]; ring
  have hdist : θ*(1-θ)*(a-b)^2=(c-b)*(a-c) := by
    change θ*(1-θ)*δ^2=_
    rw [show θ*(1-θ)*δ^2=(θ*δ)*((1-θ)*δ) by ring,hθδ,hv]
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have hdelta : |moment q a-moment q b|≤q*δ := by
    simpa only [δ,abs_of_pos (sub_pos.mpr hab)] using moment_abs_difference_le_sub hq ha hb
  have hCmax₀ := hC.trans hCmax
  have hg : 0≤g := by
    dsimp only [g]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hC₁]) hκ)
      (by norm_num)) (sub_nonneg.mpr hbc)) (sub_nonneg.mpr hca)
  have hmismatch : C*(t-θ)*(moment q a-moment q b)≤q*g := by
    rcases lt_trichotomy 0 (a+b) with hsign | hsign | hsign
    · have hmag : |b|≤|a| := abs_le.mpr
        ⟨(neg_le_neg (le_abs_self a)).trans (by linarith only [hsign]),
          hab.le.trans (le_abs_self a)⟩
      have hm : 0≤moment q a-moment q b :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hmag hq₀)
      have hs : Cmax*(t-θ)*δ≤g := by
        calc
          _ = Cmax*(t*δ-(c-b)) := by
            rw [mul_assoc,show (t-θ)*δ=t*δ-θ*δ by ring,hθδ]
          _ ≤ Cmax*(tHi*δ-(c-b)) := by gcongr
          _ ≤ _ := hFirst hsign
      exact capped_product_le hC hCmax hq₀ hm (by simpa only [abs_of_nonneg hm] using hdelta) hg hs
    · have hs : a= -b := by linarith only [hsign]
      have hm : moment q a=moment q b := by simp only [hs,moment,abs_neg]
      simpa only [hm,sub_self,mul_zero] using mul_nonneg hq₀ hg
    · have hmag : |a|≤|b| := abs_le.mpr
        ⟨(neg_abs_le b).trans hab.le,(show a≤ -b by linarith only [hsign]).trans (neg_le_abs b)⟩
      have hm : 0≤moment q b-moment q a :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg a) hmag hq₀)
      have hm' : moment q b-moment q a≤q*δ := by
        have E : moment q a-moment q b= -(moment q b-moment q a) := by ring
        simpa only [E,abs_neg,abs_of_nonneg hm] using hdelta
      have hs : Cmax*(θ-t)*δ≤g := by
        calc
          _ = Cmax*((c-b)-t*δ) := by
            rw [mul_assoc,show (θ-t)*δ=θ*δ-t*δ by ring,hθδ]
          _ ≤ Cmax*((c-b)-tLo*δ) := by gcongr
          _ ≤ _ := hSecond hsign
      calc
        _ = C*(θ-t)*(moment q b-moment q a) := by ring
        _ ≤ _ := capped_product_le hC hCmax hq₀ hm hm' hg hs
  have hbudget : q*g≤q*(q-1)*(2-C)/2*((c-b)*(a-c)) := by
    dsimp only [g]
    have hscale : (2-Cmax)*κ≤(2-C)*(q-1) :=
      mul_le_mul (by linarith only [hCmax]) hκq hκ (by linarith only [hCmax,hC₁])
    have hprod := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hca)
    calc
      _ = q*((2-Cmax)*κ/2*((c-b)*(a-c))) := by ring
      _ ≤ q*((2-C)*(q-1)/2*((c-b)*(a-c))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hscale (by norm_num)) hprod) hq₀
      _ = _ := by ring
  have H := pairedMomentResidual_le_jensen (t:=t) hq hq₂ (hCmax.trans hC₁) ha hb hθ hθ₁ hc
  rw [hdist] at H
  exact H.trans (sub_nonpos.mpr (hmismatch.trans hbudget))

def pairedQuadratic (α β γ η ζ a b c : ℝ) : ℝ :=
  α*(c-b)*(a-c)+β*a+γ*b+η*c+ζ

private theorem concaveOn_pairedQuadratic_left (α β γ η ζ b c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun a => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_right (α β γ η ζ a c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun b => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_middle (α β γ η ζ a b l h : ℝ) (hα : 0≤α) :
    ConcaveOn ℝ (Icc l h) (fun c => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t hs ht hst
  simp only [smul_eq_mul]
  calc
    _ ≤ s*pairedQuadratic α β γ η ζ a b x+t*pairedQuadratic α β γ η ζ a b y+
          α*s*t*(x-y)^2 := le_add_of_nonneg_right (by positivity)
    _ = _ := by
      simp only [pairedQuadratic]
      rw [show t=1-s by linarith only [hst]]
      ring

private theorem nonneg_of_interval_endpoints {f : ℝ → ℝ} {l h x : ℝ}
    (hc : ConcaveOn ℝ (Icc l h) f) (hx : x∈Icc l h) (hl : 0≤f l) (hh : 0≤f h) :
    0≤f x := by
  have hlo : l≤h := hx.1.trans hx.2
  exact (le_min hl hh).trans (hc.min_le_of_mem_Icc ⟨le_rfl,hlo⟩ ⟨hlo,le_rfl⟩ hx)

/-- A singleton interval fixes one ray coordinate, leaving four rectangle corners. -/
theorem pairedQuadratic_nonneg_of_corners {α β γ η ζ a b c aLo aHi bLo bHi cLo cHi : ℝ}
    (hα : 0≤α) (ha : a∈Icc aLo aHi) (hb : b∈Icc bLo bHi) (hc : c∈Icc cLo cHi)
    (corners : ∀ x y z : ℝ, (x=aLo ∨ x=aHi) → (y=bLo ∨ y=bHi) → (z=cLo ∨ z=cHi) →
      0≤pairedQuadratic α β γ η ζ x y z) :
    0≤pairedQuadratic α β γ η ζ a b c := by
  have alongC (x y : ℝ) (hx : x=aLo ∨ x=aHi) (hy : y=bLo ∨ y=bHi) :
      0≤pairedQuadratic α β γ η ζ x y c :=
    nonneg_of_interval_endpoints (f:=fun z => pairedQuadratic α β γ η ζ x y z)
      (concaveOn_pairedQuadratic_middle α β γ η ζ x y cLo cHi hα) hc
      (corners x y cLo hx hy (Or.inl rfl)) (corners x y cHi hx hy (Or.inr rfl))
  have alongB (x : ℝ) (hx : x=aLo ∨ x=aHi) :
      0≤pairedQuadratic α β γ η ζ x b c :=
    nonneg_of_interval_endpoints (f:=fun y => pairedQuadratic α β γ η ζ x y c)
      (concaveOn_pairedQuadratic_right α β γ η ζ x c bLo bHi) hb
      (alongC x bLo hx (Or.inl rfl)) (alongC x bHi hx (Or.inr rfl))
  exact nonneg_of_interval_endpoints (f:=fun x => pairedQuadratic α β γ η ζ x b c)
    (concaveOn_pairedQuadratic_left α β γ η ζ b c aLo aHi) ha
    (alongB aLo (Or.inl rfl)) (alongB aHi (Or.inr rfl))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def pairedRayCoordinates (omitted : Fin 3) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![z 1, -z 2, -z 0], ![z 0, -z 2, -z 1], ![z 0, z 1, z 2]] omitted

def pairedRayIndex (omitted : Fin 3) : Fin 3 → Fin 3 :=
  ![![1, 2, 0], ![0, 2, 1], ![0, 1, 2]] omitted

theorem pairedRay_magnitude (omitted j : Fin 3) (z : Fin 3 → ℝ) :
    |pairedRayCoordinates omitted z j| = |z (pairedRayIndex omitted j)| := by
  fin_cases omitted <;> fin_cases j <;>
    simp [pairedRayCoordinates, pairedRayIndex, Matrix.cons_val_two]

theorem omitted_residual_eq_paired {q C t : ℝ} (z beta : Fin 3 → ℝ) (omitted : Fin 3)
    (hsum : (∑ j, beta j) = 1)
    (hC : C = 1 + beta (pairedRayIndex omitted 2))
    (ht : C * t = 1 - beta (pairedRayIndex omitted 0)) :
    moment q (z 2 - z 0 - z 1) - (∑ j, beta j * moment q (z j)) =
      let w := pairedRayCoordinates omitted z
      pairedMomentResidual q C t (w 0) (w 1) (w 2) := by
  let w := pairedRayCoordinates omitted z
  let b := fun j => beta (pairedRayIndex omitted j)
  change _ = pairedMomentResidual q C t (w 0) (w 1) (w 2)
  have hsum' : b 0 + b 1 + b 2 = 1 := by
    rw [Fin.sum_univ_three] at hsum
    fin_cases omitted <;> simp [b, pairedRayIndex, Matrix.cons_val_two] <;>
      linarith only [hsum]
  have hraw : w 0 + w 1 - w 2 = -(z 2 - z 0 - z 1) := by
    fin_cases omitted <;> simp [w, pairedRayCoordinates, Matrix.cons_val_two] <;> ring
  have hm (j : Fin 3) : moment q (w j) = moment q (z (pairedRayIndex omitted j)) := by
    unfold moment
    rw [pairedRay_magnitude]
  have hsumMoment :
      b 0 * moment q (w 0) + b 1 * moment q (w 1) + b 2 * moment q (w 2) =
        ∑ j, beta j * moment q (z j) := by
    rw [hm, hm, hm, Fin.sum_univ_three]
    fin_cases omitted <;> simp [b, pairedRayIndex, Matrix.cons_val_two] <;> ring
  have hFirst : 1 - C * t = b 0 := by linarith only [ht]
  have hSecond : 1 - C * (1 - t) = b 1 := by
    rw [mul_sub, mul_one]
    linarith only [hC, ht, hsum']
  have hThird : 1 - C = - b 2 := by linarith only [hC]
  unfold pairedMomentResidual
  rw [hraw, moment_even, hFirst, hSecond, hThird, ← hsumMoment]
  ring


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

private def rationalRayPowerBounds (r : RayRectangle) (main : Fin 3)
    (lower upper : Fin 3 → ℚ) : Prop :=
  let ranges := monotoneRayBounds r main
  ∀ j, maximumMagnitude (ranges j) ≤ 1 ∧
    (0 ≤ lower j ∧ lower j ^ 5 ≤ minimumMagnitude (ranges j) ^ 8) ∧
    (0 ≤ upper j ∧ maximumMagnitude (ranges j) ^ 19 ≤ upper j ^ 12)

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) :
    Decidable (rationalRayPowerBounds r main lower upper) := by
  unfold rationalRayPowerBounds
  infer_instance

private def rationalRayBudget (p : RayProfile) (lower upper : Fin 3 → ℚ) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * lower j else p.omittedBeta j * upper j

private def rationalOmittedValid (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ)
    (p : RayProfile) : Prop :=
  let cap := maximumMagnitude (omittedRayBounds (monotoneRayBounds r main))
  let budget := rationalRayBudget p lower upper
  0 ≤ budget ∧ ((cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) (p : RayProfile) :
    Decidable (rationalOmittedValid r main lower upper p) := by
  unfold rationalOmittedValid
  infer_instance

private theorem omitted_residual_nonpos_of_rational_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} {lower upper : Fin 3 → ℚ} (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (powers : rationalRayPowerBounds r main lower upper)
    (valid : rationalOmittedValid r main lower upper p)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  change moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have hcontains (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have hargs : ((omittedRayBounds ranges).Contains (z 2 - z 0 - z 1)) := by
    have h₀ := hcontains 0
    have h₁ := hcontains 1
    have h₂ := hcontains 2
    change ((ranges 2).lo - (ranges 0).hi - (ranges 1).hi : ℚ) ≤
      z 2 - z 0 - z 1 ∧ z 2 - z 0 - z 1 ≤
        ((ranges 2).hi - (ranges 0).lo - (ranges 1).lo : ℚ)
    push_cast
    exact ⟨by linarith only [h₂.1, h₀.2, h₁.2], by linarith only [h₂.2, h₀.1, h₁.1]⟩
  have hbudget : (rationalRayBudget p lower upper : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then (p.omittedBeta j : ℝ) * (lower j : ℝ)
        else (p.omittedBeta j : ℝ) * (upper j : ℝ) := by
    unfold rationalRayBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_rational_powers z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    (fun j => lower j) (fun j => upper j) hq hq'
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => by exact_mod_cast (powers j).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (fun j => by exact_mod_cast (powers j).2.1)
    (fun j => by exact_mod_cast (powers j).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.1)
    (by exact_mod_cast valid.2) hbudget.le

theorem adaptiveCornerCheck_omitted_rational {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (lower upper : Fin 3 → ℚ) (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hm : ps.Forall RayProfile.OmittedCoherent) (powers : rationalRayPowerBounds r main lower upper)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ rationalOmittedValid r main lower upper p)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_rational_box hq hq' powers numeric hx hy)

end HlawkaSchatten.Threshold

namespace HlawkaSchatten.Threshold

private def reflectRayInterval (r : RatInterval) : RatInterval := ⟨-r.hi, -r.lo⟩

private theorem reflectRayInterval_contains {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    (reflectRayInterval r).Contains (-x) := by
  unfold reflectRayInterval RatInterval.Contains
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private def pairedRayBox (r : Fin 3 → RatInterval) (omitted : Fin 3) : Fin 3 → RatInterval :=
  ![![r 1, reflectRayInterval (r 2), reflectRayInterval (r 0)],
    ![r 0, reflectRayInterval (r 2), reflectRayInterval (r 1)], ![r 0, r 1, r 2]] omitted

private theorem pairedRayBox_contains {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    (h : ∀ j, (r j).Contains (z j)) (omitted j : Fin 3) :
    (pairedRayBox r omitted j).Contains (pairedRayCoordinates omitted z j) := by
  fin_cases omitted <;> fin_cases j <;>
    first | exact h _ | exact reflectRayInterval_contains (h _)

private def orientedRayBox (r : Fin 3 → RatInterval) (omitted : Fin 3)
    (reverse : Bool) (j : Fin 3) : RatInterval :=
  if reverse then reflectRayInterval (pairedRayBox r omitted j) else pairedRayBox r omitted j

private def orientedRayCoordinates (z : Fin 3 → ℝ) (omitted : Fin 3)
    (reverse : Bool) (j : Fin 3) : ℝ :=
  if reverse then -(pairedRayCoordinates omitted z j) else pairedRayCoordinates omitted z j

private theorem orientedRayBox_contains {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    (h : ∀ j, (r j).Contains (z j)) (omitted : Fin 3) (reverse : Bool) (j : Fin 3) :
    (orientedRayBox r omitted reverse j).Contains (orientedRayCoordinates z omitted reverse j) := by
  cases reverse
  · exact pairedRayBox_contains h omitted j
  · exact reflectRayInterval_contains (pairedRayBox_contains h omitted j)

private def rayIntervalEndpoint (r : RatInterval) (i : Fin 2) : ℚ := ![r.lo, r.hi] i

private def rationalPairedCorners (r : Fin 3 → RatInterval) (α β γ η : ℚ) : Prop :=
  ∀ i j k : Fin 2, let a := rayIntervalEndpoint (r 0) i
                  let b := rayIntervalEndpoint (r 1) j
                  let c := rayIntervalEndpoint (r 2) k
                  0 ≤ α * (c-b) * (a-c) + β*a + γ*b + η*c

private instance (r : Fin 3 → RatInterval) (α β γ η : ℚ) :
    Decidable (rationalPairedCorners r α β γ η) := by
  unfold rationalPairedCorners
  infer_instance

private theorem rationalPairedCorners_nonneg {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    {α β γ η : ℚ} (hα : 0 ≤ α) (contains : ∀ j, (r j).Contains (z j))
    (proof : rationalPairedCorners r α β γ η) :
    0 ≤ pairedQuadratic (α : ℝ) (β : ℝ) (γ : ℝ) (η : ℝ) 0 (z 0) (z 1) (z 2) := by
  refine pairedQuadratic_nonneg_of_corners (by exact_mod_cast hα) (contains 0) (contains 1) (contains 2) ?_
  intro a b c ha hb hc
  rcases ha with h | h <;> rcases hb with i | i <;> rcases hc with j | j <;>
    rw [h, i, j] <;> simp only [pairedQuadratic, add_zero]
  all_goals first
    | exact_mod_cast proof 0 0 0
    | exact_mod_cast proof 0 0 1
    | exact_mod_cast proof 0 1 0
    | exact_mod_cast proof 0 1 1
    | exact_mod_cast proof 1 0 0
    | exact_mod_cast proof 1 0 1
    | exact_mod_cast proof 1 1 0
    | exact_mod_cast proof 1 1 1

private def pairedTransfer (p : RayProfile) (omitted : Fin 3) : ℚ :=
  1 + p.omittedBeta (pairedRayIndex omitted 2)

private def pairedBlend (p : RayProfile) (omitted : Fin 3) : ℚ :=
  (1 - p.omittedBeta (pairedRayIndex omitted 0)) / pairedTransfer p omitted

private def quadraticOmittedValid (r : RayRectangle) (main : Fin 3) (p : RayProfile)
    (omitted : Fin 3) (reverse : Bool) : Prop :=
  let box := orientedRayBox (monotoneRayBounds r main) omitted reverse
  let C := pairedTransfer p omitted
  let t := pairedBlend p omitted
  let α := (2-C)*(29/100)
  0 < C ∧ C ≤ 1 ∧ (∑ j, p.omittedBeta j)=1 ∧
    (∀ j, maximumMagnitude (box j) ≤ 1) ∧
    (box 1).hi ≤ (box 2).lo ∧ (box 2).hi ≤ (box 0).lo ∧
    (0 < (box 0).hi + (box 1).hi → rationalPairedCorners box α (-C*t) (C*(t-1)) C) ∧
    ((box 0).lo + (box 1).lo < 0 → rationalPairedCorners box α (C*t) (C*(1-t)) (-C))

private instance (r : RayRectangle) (main : Fin 3) (p : RayProfile)
    (omitted : Fin 3) (reverse : Bool) : Decidable (quadraticOmittedValid r main p omitted reverse) := by
  unfold quadraticOmittedValid
  infer_instance

private theorem omitted_residual_nonpos_of_quadratic_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} {omitted : Fin 3} {reverse : Bool} (hq : 1 < q) (hq' : q ≤ 2)
    (hκ : 29 / 50 ≤ q-1) (valid : quadraticOmittedValid r main p omitted reverse)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2-z 0-z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  let box := orientedRayBox ranges omitted reverse
  let u := orientedRayCoordinates z omitted reverse
  let C := pairedTransfer p omitted
  let t := pairedBlend p omitted
  change moment q (z 2-z 0-z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have orig (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have contained (j : Fin 3) : (box j).Contains (u j) := orientedRayBox_contains orig omitted reverse j
  have hC : 0 < C := valid.1
  have hC₁ : C ≤ 1 := valid.2.1
  have hα : 0 ≤ (2-C)*(29/100) := by
    have hn : 0 ≤ 2-C := by linarith only [hC₁]
    positivity
  have hunit (j : Fin 3) : |u j| ≤ 1 :=
    (magnitude_contains (contained j)).2.2.trans (by exact_mod_cast valid.2.2.2.1 j)
  have hb : u 1 ≤ u 2 := (contained 1).2.trans
    ((show ((box 1).hi:ℝ) ≤ (box 2).lo by exact_mod_cast valid.2.2.2.2.1).trans (contained 2).1)
  have hc : u 2 ≤ u 0 := (contained 2).2.trans
    ((show ((box 2).hi:ℝ) ≤ (box 0).lo by exact_mod_cast valid.2.2.2.2.2.1).trans (contained 0).1)
  have first (h : 0 < u 0+u 1) :
      (C:ℝ)*((t:ℝ)*(u 0-u 1)-(u 2-u 1)) ≤ (2-(C:ℝ))*(29/50)/2*(u 2-u 1)*(u 0-u 2) := by
    have upper : 0 < (box 0).hi+(box 1).hi := by
      exact_mod_cast (show (0:ℝ) < ((box 0).hi:ℝ)+(box 1).hi by
        linarith only [h,(contained 0).2,(contained 1).2])
    have rule := rationalPairedCorners_nonneg hα contained (valid.2.2.2.2.2.2.1 upper)
    unfold pairedQuadratic at rule
    push_cast at rule
    nlinarith only [rule]
  have second (h : u 0+u 1 < 0) :
      (C:ℝ)*((u 2-u 1)-(t:ℝ)*(u 0-u 1)) ≤ (2-(C:ℝ))*(29/50)/2*(u 2-u 1)*(u 0-u 2) := by
    have lower : (box 0).lo+(box 1).lo < 0 := by
      exact_mod_cast (show ((box 0).lo:ℝ)+(box 1).lo < (0:ℝ) by
        linarith only [h,(contained 0).1,(contained 1).1])
    have rule := rationalPairedCorners_nonneg hα contained (valid.2.2.2.2.2.2.2 lower)
    unfold pairedQuadratic at rule
    push_cast at rule
    nlinarith only [rule]
  have done := pairedMomentResidual_nonpos_of_order hq hq'
    (show (0:ℝ) ≤ C by exact_mod_cast hC.le) (le_refl (C:ℝ))
    (show (C:ℝ) ≤ 1 by exact_mod_cast hC₁) (hunit 0) (hunit 1) hb hc
    (le_refl (t:ℝ)) (le_refl (t:ℝ)) (by norm_num) hκ first second
  have ht : C*t = 1-p.omittedBeta (pairedRayIndex omitted 0) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hC.ne'
  have identity := omitted_residual_eq_paired (q:=q) (C:=(C:ℝ)) (t:=(t:ℝ))
    z (fun j => (p.omittedBeta j : ℝ)) omitted
    (by exact_mod_cast valid.2.2.1)
    (by exact_mod_cast (rfl : C=1+p.omittedBeta (pairedRayIndex omitted 2)))
    (by exact_mod_cast ht)
  rw [identity]
  cases reverse
  · exact done
  · simpa [u, orientedRayCoordinates, pairedMomentResidual_neg] using done

theorem adaptiveCornerCheck_omitted_mixed {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (lower upper : Fin 3 → ℚ) (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hm : ps.Forall RayProfile.OmittedCoherent) (powers : rationalRayPowerBounds r main lower upper)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ rationalOmittedValid r main lower upper p ∨
      ∃ omitted : Fin 3, ∃ reverse : Bool, quadraticOmittedValid r main p omitted reverse)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric | ⟨omitted, reverse, quadratic⟩
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_rational_box hq hq' powers numeric hx hy)
  · exact Or.inr (omitted_residual_nonpos_of_quadratic_box (by linarith only [hq]) (by linarith only [hq'])
      (by linarith only [hq]) quadratic hx hy)

end HlawkaSchatten.Threshold






open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaLowerHigh10QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)]⟩,
  ⟨![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)]⟩,
  ⟨![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)],![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)],![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)],![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)],![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)],![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)],![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3315145/16777216:ℚ) (765317916369,765317916385) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (5073463/16777216:ℚ) (1502263346704,1502263346726) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (28480969/16777216:ℚ) (23135540103183,23135540103317) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (475773/1048576:ℚ) (2857858210847,2857858210874) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (572803/1048576:ℚ) (3835282506177,3835282506205) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1524349/1048576:ℚ) (18093885367824,18093885367899) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (23036499/33554432:ℚ) (5509632899482,5509632899507) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (6259283/33554432:ℚ) (698562452461,698562452476) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (10517933/33554432:ℚ) (1590248514935,1590248514958) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (39813715/33554432:ℚ) (13114008807030,13114008807057) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-784461/16777216:ℚ), (576845/8388608:ℚ), (-7035523/8388608:ℚ)]

private def mixed_000 : ℚ := (-288867/2097152:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (6805817/16777216:ℚ) (2393034072760,2393034072786) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (9971399/16777216:ℚ) (4383851642910,4383851642937) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (23583033/16777216:ℚ) (17154729666925,17154729666990) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw21,pw23]⟩

private def pw24 := cornerPower qLo qHi (8159975/16777216:ℚ) (3190490795772,3190490795799) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (228633/16777216:ℚ) (11043941641,11043941644) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (24937191/16777216:ℚ) (18741996306924,18741996307006) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (22221303/33554432:ℚ) (5203826694900,5203826694926) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (11333129/33554432:ℚ) (1789981667090,1789981667114) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (5444087/33554432:ℚ) (559960322317,559960322331) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (38998519/33554432:ℚ) (12690982197968,12690982197992) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(-221061/8388608:ℚ), (1783623/4194304:ℚ), (-3513439/4194304:ℚ)]

private def mixed_0010 : ℚ := (1079991/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw31,pw32,pw33] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw34 := cornerPower qLo qHi (18938481/33554432:ℚ) (4039129596099,4039129596127) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (6227343/33554432:ℚ) (692921071409,692921071424) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2161265/33554432:ℚ) (129492107002,129492107008) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (44104305/33554432:ℚ) (15423549344538,15423549344586) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (6843543/8388608:ℚ) (7242278291340,7242278291359) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (552087/8388608:ℚ) (133991651796,133991651803) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1545065/8388608:ℚ) (684635897182,684635897198) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8940695/8388608:ℚ) (11063026391861,11063026391871) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-1766225/8388608:ℚ), (-143369/4194304:ℚ), (-14934629/16777216:ℚ)]

private def mixed_00110 : ℚ := (-859571/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw48 := cornerPower qLo qHi (6134291/8388608:ℚ) (6089240657132,6089240657156) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (157165/8388608:ℚ) (18291119338,18291119342) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (10328595/8388608:ℚ) (13906040781522,13906040781556) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (6747947/8388608:ℚ) (7082590590263,7082590590282) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1640661/8388608:ℚ) (752979178750,752979178767) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (456491/8388608:ℚ) (99128602781,99128602787) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (8845099/8388608:ℚ) (10876130794844,10876130794853) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(-576181/4194304:ℚ), (1283939/2097152:ℚ), (-14985057/16777216:ℚ)]

private def mixed_001110 : ℚ := (414099/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw46,pw45,pw56] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw57 := cornerPower qLo qHi (12803043/16777216:ℚ) (6515005641484,6515005641506) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (1877021/16777216:ℚ) (310672784259,310672784270) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (220131/16777216:ℚ) (10400141598,10400141601) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (19094499/16777216:ℚ) (12275988205451,12275988205471) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (29854631/33554432:ℚ) (8309633724513,8309633724527) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (494503/33554432:ℚ) (12502960520,12502960524) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (3699801/33554432:ℚ) (303588306304,303588306314) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (34048935/33554432:ℚ) (10234586063600,10234586063604) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw42,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-732889/2097152:ℚ), (-383307/2097152:ℚ), (-7778937/8388608:ℚ)]

private def mixed_0011110 : ℚ := (-1411537/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw66,pw45,pw68] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw69 := cornerPower qLo qHi (28649107/33554432:ℚ) (7784129859657,7784129859674) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (711021/33554432:ℚ) (22232220374,22232220378) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (37037715/33554432:ℚ) (11694612804277,11694612804292) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw69,pw70,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (928367/1048576:ℚ) (8244927406694,8244927406708) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (120209/1048576:ℚ) (322912258240,322912258250) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (10863/1048576:ℚ) (7151612271,7151612274) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1059439/1048576:ℚ) (10164695192776,10164695192780) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw72,pw73,pw74,pw75]⟩

private def gap6Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(-154701/524288:ℚ), (341395/524288:ℚ), (-3911621/4194304:ℚ)]

private def mixed_00111110 : ℚ := (327065/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt10 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw76,pw77,pw78] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def pw79 := cornerPower qLo qHi (8190747/8388608:ℚ) (9628744491546,9628744491551) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (197861/8388608:ℚ) (26347744798,26347744802) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw79,pw80,pw80,pw79]⟩

private def pw81 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00111111 : Fin 3 → ℚ := ![(-239523/524288:ℚ), (-811205/2097152:ℚ), (-3996443/4194304:ℚ)]

private def mixed_00111111 : ℚ := (-231215/32768:ℚ)

private def form_00111111 : CornerBilinear := cornerBilinearOf 2 shift_00111111 mixed_00111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111) (cross:=mixed_00111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111) (ps:=profiles) box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw66,pw66,pw82] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half false false

private def pw83 := cornerPower qLo qHi (19145651/33554432:ℚ) (4109384026044,4109384026071) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (22797389/33554432:ℚ) (5419267836484,5419267836509) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (44311475/33554432:ℚ) (15538535371338,15538535371387) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw83,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (1678815/2097152:ℚ) (7028290771315,7028290771335) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (630239/2097152:ℚ) (1487483077036,1487483077058) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (942625/2097152:ℚ) (2815508606583,2815508606610) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (2203103/2097152:ℚ) (10812495820830,10812495820839) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw86,pw87,pw88,pw89]⟩

private def gap7Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(466137/4194304:ℚ), (576845/8388608:ℚ), (-7035523/8388608:ℚ)]

private def mixed_01000 : ℚ := (48187/1048576:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 2 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw90,pw17,pw91] (by decide +kernel) (gx:=gap7Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half false true

private def pw92 := cornerPower qLo qHi (2884861/4194304:ℚ) (5525710156656,5525710156681) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (3406595/4194304:ℚ) (7191433001471,7191433001490) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (4982013/4194304:ℚ) (13136145366822,13136145366849) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw92,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (31158769/33554432:ℚ) (8892264866985,8892264866995) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (14381553/33554432:ℚ) (2611093300351,2611093300377) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (19172879/33554432:ℚ) (4118650657619,4118650657647) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw95,pw96,pw97,pw95]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_01001 : Fin 3 → ℚ := ![(-467917/4194304:ℚ), (1037711/8388608:ℚ), (-410531/524288:ℚ)]

private def mixed_01001 : ℚ := (-91123/524288:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 2 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw99,pw55,pw56] (by decide +kernel) (gx:=gap8Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 false check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def box_0101000 : RayRectangle := box_010100.half false false

private def pw100 := cornerPower qLo qHi (12469931/16777216:ℚ) (6248392707028,6248392707051) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (4081323/16777216:ℚ) (1064048732140,1064048732159) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (6404437/16777216:ℚ) (2173236381649,2173236381674) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (18761387/16777216:ℚ) (11938288711579,11938288711596) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (29146441/33554432:ℚ) (7999388386674,7999388386689) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3980617/33554432:ℚ) (340912175561,340912175572) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (8602295/33554432:ℚ) (1156304737216,1156304737236) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33340745/33554432:ℚ) (9899251914361,9899251914365) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw104,pw105,pw106,pw107]⟩

private def gap9Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_0101000 : Fin 3 → ℚ := ![(455977/2097152:ℚ), (-143369/4194304:ℚ), (-14934629/16777216:ℚ)]

private def mixed_0101000 : ℚ := (65547/262144:ℚ)

private def form_0101000 : CornerBilinear := cornerBilinearOf 2 shift_0101000 mixed_0101000

private theorem check_0101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101000) (cross:=mixed_0101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101000) (ps:=profiles) box_0101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt8 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw43,pw32,pw109] (by decide +kernel) (gx:=gap9Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0101001 : RayRectangle := box_010100.half false true

private def pw110 := cornerPower qLo qHi (15652053/16777216:ℚ) (8958094128457,8958094128467) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3069141/16777216:ℚ) (677280109110,677280109125) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (5319467/16777216:ℚ) (1619342224110,1619342224133) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw110,pw111,pw112,pw110]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw66.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_0101001 : Fin 3 → ℚ := ![(-37125/262144:ℚ), (56053/1048576:ℚ), (-3545413/4194304:ℚ)]

private def mixed_0101001 : ℚ := (-236487/524288:ℚ)

private def form_0101001 : CornerBilinear := cornerBilinearOf 2 shift_0101001 mixed_0101001

private theorem check_0101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101001) (cross:=mixed_0101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101001) (ps:=profiles) box_0101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt17 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw113,pw18,pw82] (by decide +kernel) (gx:=gap10Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_split box_010100 false check_0101000 check_0101001

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw114 := cornerPower qLo qHi (31648863/33554432:ℚ) (9114964512560,9114964512569) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2288735/33554432:ℚ) (141804181266,141804181273) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (6099873/33554432:ℚ) (670575441723,670575441738) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw114,pw115,pw116,pw114]⟩

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_01010100 : Fin 3 → ℚ := ![(280957/2097152:ℚ), (-383307/2097152:ℚ), (-7778937/8388608:ℚ)]

private def mixed_01010100 : ℚ := (-21963/262144:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 2 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt21 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw66,pw118,pw119] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw120 := cornerPower qLo qHi (31446843/33554432:ℚ) (9022919991521,9022919991530) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (10437/33554432:ℚ) (27622334,27622337) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2107589/33554432:ℚ) (124432029020,124432029027) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (33543995/33554432:ℚ) (9995070472770,9995070472773) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw65,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (7649201/8388608:ℚ) (8639417996009,8639417996020) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (309169/8388608:ℚ) (53452230179,53452230184) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1263695/8388608:ℚ) (497834887106,497834887119) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (8173489/8388608:ℚ) (9596608788350,9596608788356) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw65,pw42,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (32056653/33554432:ℚ) (9301810223100,9301810223108) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (599373/33554432:ℚ) (16959068542,16959068546) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (3594931/33554432:ℚ) (290063000068,290063000077) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw128,pw129,pw130,pw128]⟩

private def pw131 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap11Cap : ℚ := 4*(pw131.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw77.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0101010100 : Fin 3 → ℚ := ![(571129/1048576:ℚ), (-135909/262144:ℚ), (-16261839/16777216:ℚ)]

private def mixed_0101010100 : ℚ := (132363/65536:ℚ)

private def form_0101010100 : CornerBilinear := cornerBilinearOf 2 shift_0101010100 mixed_0101010100

private theorem check_0101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010100) (cross:=mixed_0101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010100) (ps:=profiles) box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw77,pw132,pw133] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def pw134 := cornerPower qLo qHi (32205583/33554432:ℚ) (9370396910693,9370396910700) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (300273/33554432:ℚ) (5670567670,5670567674) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1348849/33554432:ℚ) (61338146388,61338146393) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (33254159/33554432:ℚ) (9858536053478,9858536053482) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw7,pw131,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (31607225/33554432:ℚ) (9095965171232,9095965171241) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (149945/33554432:ℚ) (1886369387,1886369390) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2995783/33554432:ℚ) (217267454109,217267454117) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (32655801/33554432:ℚ) (9578863932451,9578863932457) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw131,pw65,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (2030519/2097152:ℚ) (9501109131710,9501109131717) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1097/2097152:ℚ) (62960351,62960354) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (132169/2097152:ℚ) (125098480537,125098480544) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw131,pw131,![pw142,pw143,pw144,pw142]⟩

private def pw145 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap13Cap : ℚ := 4*(pw145.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw145 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw146.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_010101010100 : Fin 3 → ℚ := ![(29807/131072:ℚ), (-58613/131072:ℚ), (-16187107/16777216:ℚ)]

private def mixed_010101010100 : ℚ := (-122339/16384:ℚ)

private def form_010101010100 : CornerBilinear := cornerBilinearOf 2 shift_010101010100 mixed_010101010100

private theorem check_010101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010100) (cross:=mixed_010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010100) (ps:=profiles) box_010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw146,pw147,pw81] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def box_0101010101010 : RayRectangle := box_010101010101.half false false

private def pw148 := cornerPower qLo qHi (16188429/16777216:ℚ) (9449503798699,9449503798706) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (64499/16777216:ℚ) (1486110172,1486110176) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (850931/16777216:ℚ) (88664558879,88664558884) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16450573/16777216:ℚ) (9693178654261,9693178654266) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw145,pw131,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (4127313/4194304:ℚ) (9748036596562,9748036596566) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (66991/4194304:ℚ) (14203242898,14203242901) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (132527/4194304:ℚ) (41878655960,41878655965) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (4061777/4194304:ℚ) (9503849593788,9503849593794) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw145,pw7,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap15Cap : ℚ := 4*(pw156.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw156 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw145.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw145 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101010 : Fin 3 → ℚ := ![(1657/65536:ℚ), (-33117/524288:ℚ), (-3996443/4194304:ℚ)]

private def mixed_0101010101010 : ℚ := (-84241/8192:ℚ)

private def form_0101010101010 : CornerBilinear := cornerBilinearOf 2 shift_0101010101010 mixed_0101010101010

private theorem check_0101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101010) (cross:=mixed_0101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101010) (ps:=profiles) box_0101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt15 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw81] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0101010101011 : RayRectangle := box_010101010101.half false true

private def pw157 := cornerPower qLo qHi (16661091/16777216:ℚ) (9890517706984,9890517706988) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (116125/16777216:ℚ) (3774046378,3774046381) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (640413/16777216:ℚ) (56508199450,56508199455) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (16136803/16777216:ℚ) (9401785350214,9401785350221) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw131,pw7,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw161.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101011 : Fin 3 → ℚ := ![(-20767/131072:ℚ), (37437/262144:ℚ), (-7968805/8388608:ℚ)]

private def mixed_0101010101011 : ℚ := (-24029/1024:ℚ)

private def form_0101010101011 : CornerBilinear := cornerBilinearOf 2 shift_0101010101011 mixed_0101010101011

private theorem check_0101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101011) (cross:=mixed_0101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101011) (ps:=profiles) box_0101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw147,pw81] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_010101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010101 :=
  adaptiveCornerCheck_split box_010101010101 false check_0101010101010 check_0101010101011

private theorem check_01010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101010 :=
  adaptiveCornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def box_010101010110 : RayRectangle := box_01010101011.half true false

private def pw162 := cornerPower qLo qHi (16374817/16777216:ℚ) (9622524858773,9622524858779) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (121889/16777216:ℚ) (4075237475,4075237478) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1450975/16777216:ℚ) (206580734625,206580734633) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (15850529/16777216:ℚ) (9138801652717,9138801652726) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw65,pw131,![pw162,pw163,pw164,pw165]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw146.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010110 : Fin 3 → ℚ := ![(28191/32768:ℚ), (-544889/524288:ℚ), (-16518935/16777216:ℚ)]

private def mixed_010101010110 : ℚ := (94049/8192:ℚ)

private def form_010101010110 : CornerBilinear := cornerBilinearOf 2 shift_010101010110 mixed_010101010110

private theorem check_010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110) (cross:=mixed_010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110) (ps:=profiles) box_010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt26 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw66,pw81] (by decide +kernel) (gx:=gap18Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_010101010111 : RayRectangle := box_01010101011.half true true

private def box_0101010101110 : RayRectangle := box_010101010111.half true false

private def pw166 := cornerPower qLo qHi (32893833/33554432:ℚ) (9689764041010,9689764041015) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (136311/33554432:ℚ) (1621838378,1621838381) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1709175/33554432:ℚ) (89269182960,89269182965) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (32369545/33554432:ℚ) (9446121124463,9446121124469) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw131,pw145,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (33129881/33554432:ℚ) (9800204372892,9800204372896) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (99737/33554432:ℚ) (988481202,988481205) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (2521703/33554432:ℚ) (165353525999,165353526007) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (31557017/33554432:ℚ) (9073074819442,9073074819451) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw65,pw145,![pw170,pw171,pw172,pw173]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw161.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101110 : Fin 3 → ℚ := ![(156761/262144:ℚ), (-168667/262144:ℚ), (-4077845/4194304:ℚ)]

private def mixed_0101010101110 : ℚ := (12641/4096:ℚ)

private def form_0101010101110 : CornerBilinear := cornerBilinearOf 2 shift_0101010101110 mixed_0101010101110

private theorem check_0101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101110) (cross:=mixed_0101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101110) (ps:=profiles) box_0101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt34 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw147,pw117] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_0101010101111 : RayRectangle := box_010101010111.half true true

private def box_01010101011110 : RayRectangle := box_0101010101111.half true false

private def pw174 := cornerPower qLo qHi (33071495/33554432:ℚ) (9772844189665,9772844189670) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (220793/33554432:ℚ) (3483252339,3483252342) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (1531513/33554432:ℚ) (75015841308,75015841313) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (32285063/33554432:ℚ) (9407075863772,9407075863779) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw131,pw156,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (16667695/16777216:ℚ) (9896732003721,9896732003724) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (21551/16777216:ℚ) (261500940,261500943) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (1158097/16777216:ℚ) (144510107853,144510107860) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (15750191/16777216:ℚ) (9047279888968,9047279888977) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw65,pw156,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw183 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw183.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101011110 : Fin 3 → ℚ := ![(116273/262144:ℚ), (-18743/131072:ℚ), (-16180199/16777216:ℚ)]

private def mixed_01010101011110 : ℚ := (-27847/4096:ℚ)

private def form_01010101011110 : CornerBilinear := cornerBilinearOf 2 shift_01010101011110 mixed_01010101011110

private theorem check_01010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011110) (cross:=mixed_01010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011110) (ps:=profiles) box_01010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw147,pw117] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01010101011111 : RayRectangle := box_0101010101111.half true true

private def box_010101010111110 : RayRectangle := box_01010101011111.half false false

private def pw184 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (8320407/8388608:ℚ) (9871446260348,9871446260352) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (2665/8388608:ℚ) (28563587,28563590) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (461417/8388608:ℚ) (100829377064,100829377070) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (7992727/8388608:ℚ) (9262406516625,9262406516633) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw184,pw156,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (33496067/33554432:ℚ) (9972444992411,9972444992414) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (58365/33554432:ℚ) (422806446,422806449) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (1631229/33554432:ℚ) (82903303620,82903303626) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (31923203/33554432:ℚ) (9240510649829,9240510649837) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw184,pw7,![pw189,pw190,pw191,pw192]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw146.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw182.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw182 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010111110 : Fin 3 → ℚ := ![(88259/262144:ℚ), (-192111/131072:ℚ), (-4049299/4194304:ℚ)]

private def mixed_010101010111110 : ℚ := (4531/256:ℚ)

private def form_010101010111110 : CornerBilinear := cornerBilinearOf 2 shift_010101010111110 mixed_010101010111110

private theorem check_010101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010111110) (cross:=mixed_010101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010111110) (ps:=profiles) box_010101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt32 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw117] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_010101010111111 : RayRectangle := box_01010101011111.half false true

private def box_0101010101111110 : RayRectangle := box_010101010111111.half true false

private theorem check_0101010101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101111110 :=
  adaptiveCornerCheck_omitted (r:=box_0101010101111110) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(2898197679,2898197682),
    (585276634656,585276634690),
    (390184423104,390184423130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9652961488704,9652961488714),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0101010101111111 : RayRectangle := box_010101010111111.half true true

private theorem check_0101010101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0101010101111111) (main:=2) ![(1959/262144:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_010101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010111111 :=
  adaptiveCornerCheck_split box_010101010111111 true check_0101010101111110 check_0101010101111111

private theorem check_01010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011111 :=
  adaptiveCornerCheck_split box_01010101011111 false check_010101010111110 check_010101010111111

private theorem check_0101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101111 :=
  adaptiveCornerCheck_split box_0101010101111 true check_01010101011110 check_01010101011111

private theorem check_010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010111 :=
  adaptiveCornerCheck_split box_010101010111 true check_0101010101110 check_0101010101111

private theorem check_01010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011 :=
  adaptiveCornerCheck_split box_01010101011 true check_010101010110 check_010101010111

private theorem check_0101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101 :=
  adaptiveCornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw193 := cornerPower qLo qHi (4103363/4194304:ℚ) (9658533936121,9658533936126) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (171203/4194304:ℚ) (62842241248,62842241253) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (615229/4194304:ℚ) (477241978192,477241978205) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (3841219/4194304:ℚ) (8698992505619,8698992505630) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw42,pw65,![pw193,pw194,pw195,pw196]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw77.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010110 : Fin 3 → ℚ := ![(560133/1048576:ℚ), (-693081/1048576:ℚ), (-16250843/16777216:ℚ)]

private def mixed_0101010110 : ℚ := (17613/4096:ℚ)

private def form_0101010110 : CornerBilinear := cornerBilinearOf 2 shift_0101010110 mixed_0101010110

private theorem check_0101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010110) (cross:=mixed_0101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010110) (ps:=profiles) box_0101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt23 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw147,pw45,pw81] (by decide +kernel) (gx:=gap23Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def box_01010101110 : RayRectangle := box_0101010111.half true false

private def box_010101011100 : RayRectangle := box_01010101110.half false false

private def pw197 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (506721/524288:ℚ) (9474165064986,9474165064993) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (15201/524288:ℚ) (36543211809,36543211814) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (66719/524288:ℚ) (381022618163,381022618174) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (490337/524288:ℚ) (8993253095786,8993253095796) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw197,pw65,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (33077833/33554432:ℚ) (9775812865078,9775812865082) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (571977/33554432:ℚ) (15746997583,15746997586) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3622327/33554432:ℚ) (293574347796,293574347806) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (30980681/33554432:ℚ) (8811845886499,8811845886509) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw197,pw131,![pw202,pw203,pw204,pw205]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw77.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101011100 : Fin 3 → ℚ := ![(241381/524288:ℚ), (-259277/524288:ℚ), (-16099585/16777216:ℚ)]

private def mixed_010101011100 : ℚ := (11323/4096:ℚ)

private def form_010101011100 : CornerBilinear := cornerBilinearOf 2 shift_010101011100 mixed_010101011100

private theorem check_010101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101011100) (cross:=mixed_010101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101011100) (ps:=profiles) box_010101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt33 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw132,pw117] (by decide +kernel) (gx:=gap24Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_010101011101 : RayRectangle := box_01010101110.half false true

private def pw206 := cornerPower qLo qHi (16723497/16777216:ℚ) (9949298602647,9949298602650) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (470569/16777216:ℚ) (34672497001,34672497005) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (2150871/16777216:ℚ) (385519353745,385519353757) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (15150633/16777216:ℚ) (8507528433376,8507528433388) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw42,pw131,![pw206,pw207,pw208,pw209]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw147.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101011101 : Fin 3 → ℚ := ![(91363/262144:ℚ), (-103099/262144:ℚ), (-3980905/4194304:ℚ)]

private def mixed_010101011101 : ℚ := (27599/16384:ℚ)

private def form_010101011101 : CornerBilinear := cornerBilinearOf 2 shift_010101011101 mixed_010101011101

private theorem check_010101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101011101) (cross:=mixed_010101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101011101) (ps:=profiles) box_010101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt40 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw132,pw98] (by decide +kernel) (gx:=gap25Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_01010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101110 :=
  adaptiveCornerCheck_split box_01010101110 false check_010101011100 check_010101011101

private def box_01010101111 : RayRectangle := box_0101010111.half true true

private def box_010101011110 : RayRectangle := box_01010101111.half true false

private def box_0101010111100 : RayRectangle := box_010101011110.half false false

private def pw210 := cornerPower qLo qHi (4177385/4194304:ℚ) (9936141192786,9936141192790) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (48617/4194304:ℚ) (8545074881,8545074884) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (410135/4194304:ℚ) (250963721086,250963721095) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (3849705/4194304:ℚ) (8729471620405,8729471620416) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw197,pw145,![pw210,pw211,pw212,pw213]⟩

private def shift_0101010111100 : Fin 3 → ℚ := ![(274089/524288:ℚ), (-196103/262144:ℚ), (-8116257/8388608:ℚ)]

private def mixed_0101010111100 : ℚ := (4875/1024:ℚ)

private def form_0101010111100 : CornerBilinear := cornerBilinearOf 2 shift_0101010111100 mixed_0101010111100

private theorem check_0101010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010111100) (cross:=mixed_0101010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010111100) (ps:=profiles) box_0101010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt42 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw66,pw117] (by decide +kernel) (gx:=gap24Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_0101010111101 : RayRectangle := box_010101011110.half false true

private theorem check_0101010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0101010111101) (main:=2) ![(11877/524288:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011110 :=
  adaptiveCornerCheck_split box_010101011110 false check_0101010111100 check_0101010111101

private def box_010101011111 : RayRectangle := box_01010101111.half true true

private theorem check_010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_010101011111) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101111 :=
  adaptiveCornerCheck_split box_01010101111 true check_010101011110 check_010101011111

private theorem check_0101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111 :=
  adaptiveCornerCheck_split box_0101010111 true check_01010101110 check_01010101111

private theorem check_010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def box_010101100 : RayRectangle := box_01010110.half false false

private def pw214 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (30367413/33554432:ℚ) (8536982746225,8536982746237) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (5201589/33554432:ℚ) (520945625147,520945625160) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (9478475/33554432:ℚ) (1348458181515,1348458181536) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (32464565/33554432:ℚ) (9490108038510,9490108038517) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw214,pw15,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (32529119/33554432:ℚ) (9520034554065,9520034554071) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3168991/33554432:ℚ) (237511502122,237511502131) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (7316769/33554432:ℚ) (894658691130,894658691148) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (30431967/33554432:ℚ) (8565763927513,8565763927525) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw214,pw42,![pw219,pw220,pw221,pw222]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw66.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101100 : Fin 3 → ℚ := ![(127259/262144:ℚ), (-543351/1048576:ℚ), (-16294989/16777216:ℚ)]

private def mixed_010101100 : ℚ := (85179/32768:ℚ)

private def form_010101100 : CornerBilinear := cornerBilinearOf 2 shift_010101100 mixed_010101100

private theorem check_010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101100) (cross:=mixed_010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101100) (ps:=profiles) box_010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw132,pw113,pw81] (by decide +kernel) (gx:=gap26Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_010101101 : RayRectangle := box_01010110.half false true

private def box_0101011010 : RayRectangle := box_010101101.half true false

private def pw223 := cornerPower qLo qHi (31433781/33554432:ℚ) (9016980545258,9016980545267) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (4170805/33554432:ℚ) (367086909023,367086909034) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (8412107/33554432:ℚ) (1116048433761,1116048433780) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw214,pw214,![pw223,pw224,pw225,pw223]⟩

private def pw226 := cornerPower qLo qHi (32355555/33554432:ℚ) (9439651207368,9439651207375) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (5092579/33554432:ℚ) (503748191259,503748191272) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (9587485/33554432:ℚ) (1373120871942,1373120871963) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (30258403/33554432:ℚ) (8488462220533,8488462220545) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw214,![pw226,pw227,pw228,pw229]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw45.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101011010 : Fin 3 → ℚ := ![(171559/1048576:ℚ), (-62549/1048576:ℚ), (-7612309/8388608:ℚ)]

private def mixed_0101011010 : ℚ := (14919/65536:ℚ)

private def form_0101011010 : CornerBilinear := cornerBilinearOf 2 shift_0101011010 mixed_0101011010

private theorem check_0101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011010) (cross:=mixed_0101011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011010) (ps:=profiles) box_0101011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt22 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw45,pw46,pw117] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0101011011 : RayRectangle := box_010101101.half true true

private def pw230 := cornerPower qLo qHi (33430517/33554432:ℚ) (9941531305460,9941531305464) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (4070389/33554432:ℚ) (353178048283,353178048293) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (8512523/33554432:ℚ) (1137237475735,1137237475755) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (29236213/33554432:ℚ) (8038474459449,8038474459464) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw230,pw231,pw232,pw233]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101011011 : Fin 3 → ℚ := ![(93965/524288:ℚ), (-53945/524288:ℚ), (-15360641/16777216:ℚ)]

private def mixed_0101011011 : ℚ := (2547/8192:ℚ)

private def form_0101011011 : CornerBilinear := cornerBilinearOf 2 shift_0101011011 mixed_0101011011

private theorem check_0101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011011) (cross:=mixed_0101011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011011) (ps:=profiles) box_0101011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt46 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw132,pw113,pw98] (by decide +kernel) (gx:=gap27Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101101 :=
  adaptiveCornerCheck_split box_010101101 true check_0101011010 check_0101011011

private theorem check_01010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010110 :=
  adaptiveCornerCheck_split box_01010110 false check_010101100 check_010101101

private def box_01010111 : RayRectangle := box_0101011.half true true

private def box_010101110 : RayRectangle := box_01010111.half true false

private def box_0101011100 : RayRectangle := box_010101110.half false false

private def box_01010111000 : RayRectangle := box_0101011100.half true false

private def pw234 := cornerPower qLo qHi (16114701/16777216:ℚ) (9381383509431,9381383509438) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (910349/16777216:ℚ) (98675872034,98675872040) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (2759667/16777216:ℚ) (572276875803,572276875817) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (15590413/16777216:ℚ) (8902243876430,8902243876440) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw42,pw197,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (33090481/33554432:ℚ) (9781738095476,9781738095481) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (2681777/33554432:ℚ) (182296147071,182296147079) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (6755407/33554432:ℚ) (788333865389,788333865405) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (29944753/33554432:ℚ) (8349426396376,8349426396389) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw214,pw197,![pw238,pw239,pw240,pw241]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw147.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010111000 : Fin 3 → ℚ := ![(61257/262144:ℚ), (-94605/524288:ℚ), (-15586707/16777216:ℚ)]

private def mixed_01010111000 : ℚ := (19177/32768:ℚ)

private def form_01010111000 : CornerBilinear := cornerBilinearOf 2 shift_01010111000 mixed_01010111000

private theorem check_01010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010111000) (cross:=mixed_01010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010111000) (ps:=profiles) box_01010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt50 pt46 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw66,pw76,pw117] (by decide +kernel) (gx:=gap26Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_01010111001 : RayRectangle := box_0101011100.half true true

private def box_010101110010 : RayRectangle := box_01010111001.half false false

private def pw242 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (32655735/33554432:ℚ) (9578833248143,9578833248149) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (2247031/33554432:ℚ) (137730719951,137730719958) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (6141577/33554432:ℚ) (677856429613,677856429628) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (30558583/33554432:ℚ) (8622318995391,8622318995403) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw242,pw197,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (4154921/4194304:ℚ) (9851586986728,9851586986732) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (222761/4194304:ℚ) (95379913180,95379913186) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (694743/4194304:ℚ) (578634943221,578634943235) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (3761705/4194304:ℚ) (8415319862034,8415319862047) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw242,pw65,![pw247,pw248,pw249,pw250]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw66.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw77.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101110010 : Fin 3 → ℚ := ![(69781/262144:ℚ), (-64345/262144:ℚ), (-3926447/4194304:ℚ)]

private def mixed_010101110010 : ℚ := (13869/16384:ℚ)

private def form_010101110010 : CornerBilinear := cornerBilinearOf 2 shift_010101110010 mixed_010101110010

private theorem check_010101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101110010) (cross:=mixed_010101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101110010) (ps:=profiles) box_010101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt40 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw147,pw45,pw98] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_010101110011 : RayRectangle := box_01010111001.half false true

private theorem check_010101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_010101110011) (main:=2) ![(53791/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (24711/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010111001 :=
  adaptiveCornerCheck_split box_01010111001 false check_010101110010 check_010101110011

private theorem check_0101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011100 :=
  adaptiveCornerCheck_split box_0101011100 true check_01010111000 check_01010111001

private def box_0101011101 : RayRectangle := box_010101110.half false true

private theorem check_0101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0101011101) (main:=2) ![(72011/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101110 :=
  adaptiveCornerCheck_split box_010101110 false check_0101011100 check_0101011101

private def box_010101111 : RayRectangle := box_01010111.half true true

private theorem check_010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_010101111) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010111 :=
  adaptiveCornerCheck_split box_01010111 true check_010101110 check_010101111

private theorem check_0101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private def box_01011000 : RayRectangle := box_0101100.half true false

private def pw251 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (14446641/16777216:ℚ) (7889544071342,7889544071357) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (3960881/16777216:ℚ) (1014711234971,1014711234989) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (6524879/16777216:ℚ) (2238369079982,2238369080007) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (16543793/16777216:ℚ) (9780381752893,9780381752898) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw15,pw251,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (3635859/4194304:ℚ) (7973491306936,7973491306951) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1538707/4194304:ℚ) (2040527868676,2040527868700) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (2131309/4194304:ℚ) (3419791672227,3419791672254) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (4160147/4194304:ℚ) (9871233773563,9871233773567) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw251,pw3,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (3897503/4194304:ℚ) (8901880963899,8901880963909) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (1276063/4194304:ℚ) (1516738583507,1516738583529) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1869665/4194304:ℚ) (2778707476570,2778707476597) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw251,pw251,![pw260,pw261,pw262,pw260]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw263 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw263.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw263 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw264 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw265 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01011000 : Fin 3 → ℚ := ![(-11635/65536:ℚ), (93365/1048576:ℚ), (-1659231/2097152:ℚ)]

private def mixed_01011000 : ℚ := (-30455/131072:ℚ)

private def form_01011000 : CornerBilinear := cornerBilinearOf 2 shift_01011000 mixed_01011000

private theorem check_01011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011000) (cross:=mixed_01011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011000) (ps:=profiles) box_01011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw263,pw264,pw265] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_01011001 : RayRectangle := box_0101100.half true true

private def pw266 := cornerPower qLo qHi (33196941/33554432:ℚ) (9831664086404,9831664086408) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (8031117/33554432:ℚ) (1037001998207,1037001998226) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (12940403/33554432:ℚ) (2208712579949,2208712579974) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (29002637/33554432:ℚ) (7936923836626,7936923836641) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw251,pw15,![pw266,pw267,pw268,pw269]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011001 : Fin 3 → ℚ := ![(992131/2097152:ℚ), (-550743/1048576:ℚ), (-267789/262144:ℚ)]

private def mixed_01011001 : ℚ := (393907/262144:ℚ)

private def form_01011001 : CornerBilinear := cornerBilinearOf 2 shift_01011001 mixed_01011001

private theorem check_01011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011001) (cross:=mixed_01011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011001) (ps:=profiles) box_01011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt22 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw113,pw18,pw81] (by decide +kernel) (gx:=gap33Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_0101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_split box_0101100 true check_01011000 check_01011001

private def box_0101101 : RayRectangle := box_010110.half false true

private def box_01011010 : RayRectangle := box_0101101.half true false

private def pw270 := cornerPower qLo qHi (33113445/33554432:ℚ) (9792499466714,9792499466718) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (12141925/33554432:ℚ) (1996635261273,1996635261297) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (17218203/33554432:ℚ) (3473265546970,3473265546997) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (28919141/33554432:ℚ) (7900738434771,7900738434787) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw251,![pw270,pw271,pw272,pw273]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw263.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw263 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw274 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_01011010 : Fin 3 → ℚ := ![(579159/2097152:ℚ), (-102857/524288:ℚ), (-16128285/16777216:ℚ)]

private def mixed_01011010 : ℚ := (34619/65536:ℚ)

private def form_01011010 : CornerBilinear := cornerBilinearOf 2 shift_01011010 mixed_01011010

private theorem check_01011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010) (cross:=mixed_01011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010) (ps:=profiles) box_01011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt19 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw274,pw90,pw81] (by decide +kernel) (gx:=gap36Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_01011011 : RayRectangle := box_0101101.half true true

private def box_010110110 : RayRectangle := box_01011011.half true false

private def box_0101101100 : RayRectangle := box_010110110.half false false

private def pw275 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (8045497/8388608:ℚ) (9359518318070,9359518318077) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (2278329/8388608:ℚ) (1267053024479,1267053024500) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (3488839/8388608:ℚ) (2489516833604,2489516833631) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (7521209/8388608:ℚ) (8411418127048,8411418127061) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw251,pw275,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (16072863/16777216:ℚ) (9342808635401,9342808635409) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (5587103/16777216:ℚ) (1750361516669,1750361516692) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (8044385/16777216:ℚ) (3119156022652,3119156022680) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (15024287/16777216:ℚ) (8395354664604,8395354664617) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw280,pw251,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (2071389/2097152:ℚ) (9805992023377,9805992023381) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (629597/2097152:ℚ) (1485082192094,1485082192116) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (943267/2097152:ℚ) (2818548500447,2818548500474) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (1809245/2097152:ℚ) (7913203752643,7913203752659) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw280,pw275,![pw285,pw286,pw287,pw288]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw263.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw263 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw113.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101101100 : Fin 3 → ℚ := ![(57835/524288:ℚ), (1727/131072:ℚ), (-3704289/4194304:ℚ)]

private def mixed_0101101100 : ℚ := (2733/32768:ℚ)

private def form_0101101100 : CornerBilinear := cornerBilinearOf 2 shift_0101101100 mixed_0101101100

private theorem check_0101101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101101100) (cross:=mixed_0101101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101101100) (ps:=profiles) box_0101101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw46,pw16,pw98] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_0101101101 : RayRectangle := box_010110110.half false true

private theorem check_0101101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0101101101) (main:=2) ![(4365/16384:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110110 :=
  adaptiveCornerCheck_split box_010110110 false check_0101101100 check_0101101101

private def box_010110111 : RayRectangle := box_01011011.half true true

private theorem check_010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_010110111) (main:=2) ![(109149/524288:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011011 :=
  adaptiveCornerCheck_split box_01011011 true check_010110110 check_010110111

private theorem check_0101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_split box_0101101 true check_01011010 check_01011011

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def box_01011100 : RayRectangle := box_0101110.half false false

private def box_010111000 : RayRectangle := box_01011100.half true false

private def box_0101110000 : RayRectangle := box_010111000.half false false

private def pw289 := cornerPower qLo qHi (16123893/16777216:ℚ) (9389866443452,9389866443459) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (3540981/16777216:ℚ) (849581798908,849581798925) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (5896203/16777216:ℚ) (1906308975108,1906308975132) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (15075317/16777216:ℚ) (8440594472678,8440594472691) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw275,pw15,![pw289,pw290,pw291,pw292]⟩

private def pw293 := cornerPower qLo qHi (33287293/33554432:ℚ) (9874109539867,9874109539871) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (6024317/33554432:ℚ) (657458401290,657458401305) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (10752899/33554432:ℚ) (1646921798590,1646921798613) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (29092989/33554432:ℚ) (7976149188892,7976149188907) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw275,pw214,![pw293,pw294,pw295,pw296]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101110000 : Fin 3 → ℚ := ![(19083/131072:ℚ), (-50641/1048576:ℚ), (-7574519/8388608:ℚ)]

private def mixed_0101110000 : ℚ := (5971/32768:ℚ)

private def form_0101110000 : CornerBilinear := cornerBilinearOf 2 shift_0101110000 mixed_0101110000

private theorem check_0101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101110000) (cross:=mixed_0101110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101110000) (ps:=profiles) box_0101110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt48 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw76,pw263,pw98] (by decide +kernel) (gx:=gap39Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0101110001 : RayRectangle := box_010111000.half false true

private theorem check_0101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0101110001) (main:=2) ![(20383/131072:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111000 :=
  adaptiveCornerCheck_split box_010111000 false check_0101110000 check_0101110001

private def box_010111001 : RayRectangle := box_01011100.half true true

private theorem check_010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_010111001) (main:=2) ![(14263/131072:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011100 :=
  adaptiveCornerCheck_split box_01011100 true check_010111000 check_010111001

private def box_01011101 : RayRectangle := box_0101110.half false true

private theorem check_01011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01011101) (main:=2) ![(109149/524288:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_split box_0101110 false check_01011100 check_01011101

private def box_0101111 : RayRectangle := box_010111.half true true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0101111) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 true check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw297 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (26852377/33554432:ℚ) (7024698466066,7024698466086) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (18463769/33554432:ℚ) (3879840907483,3879840907510) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (23479271/33554432:ℚ) (5678417770962,5678417770986) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (35240985/33554432:ℚ) (10808284413444,10808284413452) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw297,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (27142017/33554432:ℚ) (7145171102009,7145171102028) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (31578239/33554432:ℚ) (9082747553700,9082747553709) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (35530625/33554432:ℚ) (10949417163500,10949417163510) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw297,pw0,![pw302,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (31280969/33554432:ℚ) (8947602414269,8947602414278) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (22892361/33554432:ℚ) (5455093861270,5455093861295) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (27439287/33554432:ℚ) (7269601783143,7269601783162) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw297,pw297,![pw305,pw306,pw307,pw305]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw308 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw308.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw309 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-1330677/4194304:ℚ), (1151741/4194304:ℚ), (-5172833/8388608:ℚ)]

private def mixed_011000 : ℚ := (-365463/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw55,pw117,pw309] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def pw310 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (29313855/33554432:ℚ) (8072335890015,8072335890030) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (20925247/33554432:ℚ) (4731044163821,4731044163848) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (25212097/33554432:ℚ) (6356840189259,6356840189281) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (33508159/33554432:ℚ) (9978151505440,9978151505443) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw310,pw297,![pw311,pw312,pw313,pw314]⟩

private def pw315 := cornerPower qLo qHi (1034731/1048576:ℚ) (9791537213752,9791537213757) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (510443/1048576:ℚ) (3194899908126,3194899908154) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (669205/1048576:ℚ) (4907584059356,4907584059382) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (903659/1048576:ℚ) (7899849476820,7899849476836) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw310,pw3,![pw315,pw316,pw317,pw318]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw319 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_0110010 : Fin 3 → ℚ := ![(1162239/2097152:ℚ), (-536877/1048576:ℚ), (-19254685/16777216:ℚ)]

private def mixed_0110010 : ℚ := (508855/524288:ℚ)

private def form_0110010 : CornerBilinear := cornerBilinearOf 2 shift_0110010 mixed_0110010

private theorem check_0110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110010) (cross:=mixed_0110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110010) (ps:=profiles) box_0110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt19 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw31,pw319,pw265] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw320 := cornerPower qLo qHi (31199081/33554432:ℚ) (8910505911891,8910505911901) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (18616169/33554432:ℚ) (3930720486817,3930720486845) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (23326871/33554432:ℚ) (5620110773323,5620110773348) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw310,pw310,![pw320,pw321,pw322,pw320]⟩

private def pw323 := cornerPower qLo qHi (33161593/33554432:ℚ) (9815076717314,9815076717319) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (20578681/33554432:ℚ) (4607455794295,4607455794322) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (25558663/33554432:ℚ) (6495891964655,6495891964677) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (28967289/33554432:ℚ) (7921597311689,7921597311704) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw297,pw310,![pw323,pw324,pw325,pw326]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw31.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw31.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100110 : Fin 3 → ℚ := ![(78825/1048576:ℚ), (47229/524288:ℚ), (-14150485/16777216:ℚ)]

private def mixed_01100110 : ℚ := (2301/131072:ℚ)

private def form_01100110 : CornerBilinear := cornerBilinearOf 2 shift_01100110 mixed_01100110

private theorem check_01100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100110) (cross:=mixed_01100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100110) (ps:=profiles) box_01100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw17,pw44,pw81] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def box_011001110 : RayRectangle := box_01100111.half false false

private def box_0110011100 : RayRectangle := box_011001110.half true false

private def pw327 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (32151687/33554432:ℚ) (9345554732452,9345554732459) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (17471623/33554432:ℚ) (3554636949595,3554636949623) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (22374265/33554432:ℚ) (5260715722780,5260715722806) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (30054535/33554432:ℚ) (8397994509992,8397994510005) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw310,pw327,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (16090089/16777216:ℚ) (9358684001148,9358684001155) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (9798633/16777216:ℚ) (4264076892863,4264076892890) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (12221463/16777216:ℚ) (6052215625059,6052215625083) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (15041513/16777216:ℚ) (8410616058479,8410616058492) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw332,pw310,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (33131127/33554432:ℚ) (9800788566859,9800788566863) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (18451063/33554432:ℚ) (3875609995670,3875609995698) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (23491977/33554432:ℚ) (5683289008459,5683289008483) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (28936823/33554432:ℚ) (7908396345955,7908396345971) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw332,pw327,![pw337,pw338,pw339,pw340]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw31.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw19.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110011100 : Fin 3 → ℚ := ![(84049/1048576:ℚ), (9925/131072:ℚ), (-14302655/16777216:ℚ)]

private def mixed_0110011100 : ℚ := (1657/65536:ℚ)

private def form_0110011100 : CornerBilinear := cornerBilinearOf 2 shift_0110011100 mixed_0110011100

private theorem check_0110011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110011100) (cross:=mixed_0110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110011100) (ps:=profiles) box_0110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw90,pw308,pw98] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_0110011101 : RayRectangle := box_011001110.half true true

private theorem check_0110011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110011101) (main:=2) ![(494319/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001110 :=
  adaptiveCornerCheck_split box_011001110 true check_0110011100 check_0110011101

private def box_011001111 : RayRectangle := box_01100111.half false true

private theorem check_011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011001111) (main:=2) ![(575753/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100111 :=
  adaptiveCornerCheck_split box_01100111 false check_011001110 check_011001111

private theorem check_0110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_split box_0110011 true check_01100110 check_01100111

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw341 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (14778805/16777216:ℚ) (8178983852726,8178983852740) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (16678475/16777216:ℚ) (9906878968571,9906878968574) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (16875957/16777216:ℚ) (10093442177786,10093442177790) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw341,pw0,![pw342,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (4156069/4194304:ℚ) (9855901575399,9855901575403) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (3107493/4194304:ℚ) (6216687509637,6216687509659) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (3708251/4194304:ℚ) (8226576038264,8226576038278) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (3631781/4194304:ℚ) (7959321458986,7959321459001) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw341,pw297,![pw345,pw346,pw347,pw348]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw308.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100 : Fin 3 → ℚ := ![(1473599/2097152:ℚ), (-658177/1048576:ℚ), (-23179291/16777216:ℚ)]

private def mixed_0110100 : ℚ := (224005/262144:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw67,pw81,pw265] (by decide +kernel) (gx:=gap48Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def pw349 := cornerPower qLo qHi (31393041/33554432:ℚ) (8998464858035,8998464858044) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (27198737/33554432:ℚ) (7168851610134,7168851610154) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (31521519/33554432:ℚ) (9056903759272,9056903759281) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw341,pw341,![pw349,pw350,pw351,pw349]⟩

private def pw352 := cornerPower qLo qHi (31528117/33554432:ℚ) (9059908662598,9059908662607) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (35580747/33554432:ℚ) (10973908622337,10973908622347) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw352,pw352,pw353,pw352]⟩

private def pw354 := cornerPower qLo qHi (33362931/33554432:ℚ) (9909694537032,9909694537035) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (29168627/33554432:ℚ) (8009041466986,8009041467001) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (33745933/33554432:ℚ) (10090607451197,10090607451200) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw341,![pw354,pw355,pw356,pw355]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw108.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw108.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010 : Fin 3 → ℚ := ![(131581/2097152:ℚ), (128701/1048576:ℚ), (-13704845/16777216:ℚ)]

private def mixed_01101010 : ℚ := (617/262144:ℚ)

private def form_01101010 : CornerBilinear := cornerBilinearOf 2 shift_01101010 mixed_01101010

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010) (cross:=mixed_01101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010) (ps:=profiles) box_01101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw117,pw265,pw133] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def box_0110101100 : RayRectangle := box_011010110.half true false

private def pw357 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (32318225/33554432:ℚ) (9422395312936,9422395312943) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (26026769/33554432:ℚ) (6685465735165,6685465735186) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (30596335/33554432:ℚ) (8639208102838,8639208102849) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (30221073/33554432:ℚ) (8471870048782,8471870048795) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw341,pw357,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (4047247/4194304:ℚ) (9450020976035,9450020976042) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (3522959/4194304:ℚ) (7584647827117,7584647827134) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (4079217/4194304:ℚ) (9568607631811,9568607631817) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (3785103/4194304:ℚ) (8498433504619,8498433504632) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw362,pw341,![pw363,pw364,pw365,pw366]⟩

private def pw367 := cornerPower qLo qHi (33302751/33554432:ℚ) (9881378139300,9881378139304) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (27011295/33554432:ℚ) (7090705089807,7090705089826) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (31708961/33554432:ℚ) (9142412907521,9142412907530) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (29108447/33554432:ℚ) (7982867261624,7982867261639) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw362,pw357,![pw367,pw368,pw369,pw370]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw108.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw55.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101100 : Fin 3 → ℚ := ![(69367/1048576:ℚ), (58833/524288:ℚ), (-13859475/16777216:ℚ)]

private def mixed_0110101100 : ℚ := (409/65536:ℚ)

private def form_0110101100 : CornerBilinear := cornerBilinearOf 2 shift_0110101100 mixed_0110101100

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101100) (cross:=mixed_0110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101100) (ps:=profiles) box_0110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt79 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw44,pw81,pw98] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_0110101101 : RayRectangle := box_011010110.half true true

private theorem check_0110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110101101) (main:=2) ![(423431/524288:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 true check_0110101100 check_0110101101

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011010111) (main:=2) ![(945701/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(1:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half true false

private def box_01101100 : RayRectangle := box_0110110.half false false

private def box_011011000 : RayRectangle := box_01101100.half false false

private def box_0110110000 : RayRectangle := box_011011000.half true false

private def pw371 := cornerPower qLo qHi (32218321/33554432:ℚ) (9376271767593,9376271767600) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (21732561/33554432:ℚ) (5023591115661,5023591115687) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (26501935/33554432:ℚ) (6879949268492,6879949268513) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (30121169/33554432:ℚ) (8427524404462,8427524404474) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw297,pw332,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (8066177/8388608:ℚ) (9397677267227,9397677267234) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (5969025/8388608:ℚ) (5831280539035,5831280539059) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (7138175/8388608:ℚ) (7742653685564,7742653685581) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (7541889/8388608:ℚ) (8448104102832,8448104102844) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw357,pw297,![pw375,pw376,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (4150145/4194304:ℚ) (9833644580832,9833644580836) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (2839425/4194304:ℚ) (5388409480095,5388409480121) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (3452031/4194304:ℚ) (7344049614228,7344049614246) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (3625857/4194304:ℚ) (7938753881420,7938753881435) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw357,pw332,![pw379,pw380,pw381,pw382]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw308.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw17.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110110000 : Fin 3 → ℚ := ![(75637/1048576:ℚ), (12553/131072:ℚ), (-14076709/16777216:ℚ)]

private def mixed_0110110000 : ℚ := (225/16384:ℚ)

private def form_0110110000 : CornerBilinear := cornerBilinearOf 2 shift_0110110000 mixed_0110110000

private theorem check_0110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110000) (cross:=mixed_0110110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110000) (ps:=profiles) box_0110110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt82 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw99,pw108,pw98] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_0110110001 : RayRectangle := box_011011000.half true true

private theorem check_0110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110110001) (main:=2) ![(165439/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_split box_011011000 true check_0110110000 check_0110110001

private def box_011011001 : RayRectangle := box_01101100.half false true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011011001) (main:=2) ![(188043/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half false true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101101) (main:=2) ![(423431/524288:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 false check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half true true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110111) (main:=2) ![(165439/262144:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 true check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def box_011100 : RayRectangle := box_01110.half false false

private def box_0111000 : RayRectangle := box_011100.half true false

private def box_01110000 : RayRectangle := box_0111000.half false false

private def box_011100000 : RayRectangle := box_01110000.half false false

private def box_0111000000 : RayRectangle := box_011100000.half true false

private def pw383 := cornerPower qLo qHi (2008223/2097152:ℚ) (9336287560893,9336287560900) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (828575/2097152:ℚ) (2295026270446,2295026270472) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (1137505/2097152:ℚ) (3792386222904,3792386222931) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1877151/2097152:ℚ) (8389085982839,8389085982852) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw3,pw280,![pw383,pw384,pw385,pw386]⟩

private def pw387 := cornerPower qLo qHi (32134673/33554432:ℚ) (9337717558039,9337717558046) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (15357457/33554432:ℚ) (2897445350627,2897445350655) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (20294127/33554432:ℚ) (4506886835856,4506886835883) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (30037521/33554432:ℚ) (8390460623486,8390460623499) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw327,pw3,![pw387,pw388,pw389,pw390]⟩

private def pw391 := cornerPower qLo qHi (33104531/33554432:ℚ) (9788321676621,9788321676626) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (14230163/33554432:ℚ) (2567663120163,2567663120189) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (19324269/33554432:ℚ) (4170314242636,4170314242664) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (28910227/33554432:ℚ) (7896878901761,7896878901776) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw327,pw280,![pw391,pw392,pw393,pw394]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw274.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw274 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000000 : Fin 3 → ℚ := ![(12025/131072:ℚ), (52249/1048576:ℚ), (-14544937/16777216:ℚ)]

private def mixed_0111000000 : ℚ := (2941/65536:ℚ)

private def form_0111000000 : CornerBilinear := cornerBilinearOf 2 shift_0111000000 mixed_0111000000

private theorem check_0111000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000000) (cross:=mixed_0111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000000) (ps:=profiles) box_0111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw18,pw31,pw98] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_0111000001 : RayRectangle := box_011100000.half true true

private theorem check_0111000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0111000001) (main:=2) ![(345901/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(421659/1048576:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100000 :=
  adaptiveCornerCheck_split box_011100000 true check_0111000000 check_0111000001

private def box_011100001 : RayRectangle := box_01110000.half false true

private theorem check_011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011100001) (main:=2) ![(208817/524288:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_split box_01110000 false check_011100000 check_011100001

private def box_01110001 : RayRectangle := box_0111000.half false true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01110001) (main:=2) ![(494319/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 false check_01110000 check_01110001

private def box_0111001 : RayRectangle := box_011100.half true true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0111001) (main:=2) ![(345901/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 true check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half false true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011101) (main:=2) ![(165439/262144:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(1:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 false check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01111) (main:=2) ![(345901/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw395 := cornerPower qLo qHi (17129565/33554432:ℚ) (3444968948018,3444968948046) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (24813475/33554432:ℚ) (6198279635005,6198279635028) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (42295389/33554432:ℚ) (14433016029311,14433016029349) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw395,pw396,pw395,pw397]⟩

private def pw398 := cornerPower qLo qHi (25633421/33554432:ℚ) (6526032332989,6526032333011) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (16309619/33554432:ℚ) (3187290282728,3187290282755) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (8856205/33554432:ℚ) (1210864809270,1210864809290) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (34022029/33554432:ℚ) (10221770595284,10221770595288) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(-221061/8388608:ℚ), (887999/4194304:ℚ), (-3513439/4194304:ℚ)]

private def mixed_10000 : ℚ := (105813/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt88 pt6 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw319,pw308,pw264,pw402] (by decide +kernel) (gx:=gap1Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw403 := cornerPower qLo qHi (20660515/33554432:ℚ) (4636529538649,4636529538676) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (29671133/33554432:ℚ) (8228828693926,8228828693939) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (37437731/33554432:ℚ) (11895432218704,11895432218720) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw403,pw404,pw403,pw405]⟩

private def pw406 := cornerPower qLo qHi (29502485/33554432:ℚ) (8154820310121,8154820310135) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (20829163/33554432:ℚ) (4696658892884,4696658892911) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (12725269/33554432:ℚ) (2150796703786,2150796703811) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw406,pw407,pw408,pw406]⟩

private def pw409 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(111433/4194304:ℚ), (-6437/2097152:ℚ), (-13152883/16777216:ℚ)]

private def mixed_10001 : ℚ := (-169057/1048576:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt90 pt89 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw67,pw31,pw409] (by decide +kernel) (gx:=gap1Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw410 := cornerPower qLo qHi (12101491/16777216:ℚ) (5958321230370,5958321230394) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (17258637/16777216:ℚ) (10458605887358,10458605887364) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (16295795/16777216:ℚ) (9549028510550,9549028510556) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw0,pw297,![pw410,pw411,pw410,pw412]⟩

private def pw413 := cornerPower qLo qHi (24818117/33554432:ℚ) (6200117575580,6200117575603) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (25513531/33554432:ℚ) (6477720923159,6477720923181) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (16429509/33554432:ℚ) (3224504726959,3224504726987) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (33206725/33554432:ℚ) (9836257143399,9836257143403) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw297,pw3,![pw413,pw414,pw415,pw416]⟩

private def pw417 := cornerPower qLo qHi (28814621/33554432:ℚ) (7855527745671,7855527745687) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (29905635/33554432:ℚ) (8332145528788,8332145528801) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (20426013/33554432:ℚ) (4553397006504,4553397006532) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw297,pw297,![pw417,pw418,pw419,pw417]⟩

private def shift_100100 : Fin 3 → ℚ := ![(118097/524288:ℚ), (-1164311/4194304:ℚ), (-9796477/16777216:ℚ)]

private def mixed_100100 : ℚ := (-454037/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw133,pw308,pw82] (by decide +kernel) (gx:=gap41Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def pw420 := cornerPower qLo qHi (16499595/16777216:ℚ) (9739000587384,9739000587389) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (12860533/16777216:ℚ) (6561433915711,6561433915732) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (8110987/16777216:ℚ) (3160185851738,3160185851766) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (12305291/16777216:ℚ) (6118143466471,6118143466495) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw3,pw297,![pw420,pw421,pw422,pw423]⟩

private def shift_100101 : Fin 3 → ℚ := ![(-744831/2097152:ℚ), (1697197/4194304:ℚ), (-17099791/16777216:ℚ)]

private def mixed_100101 : ℚ := (499799/1048576:ℚ)

private def form_100101 : CornerBilinear := cornerBilinearOf 2 shift_100101 mixed_100101

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101) (cross:=mixed_100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101) (ps:=profiles) box_100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt94 pt91 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw67,pw31,pw81] (by decide +kernel) (gx:=gap43Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw424 := cornerPower qLo qHi (14133727/16777216:ℚ) (7620415018892,7620415018909) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (19420705/16777216:ℚ) (12610043751361,12610043751384) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw424,pw425,pw424,pw424]⟩

private def pw426 := cornerPower qLo qHi (16170901/16777216:ℚ) (9433292489888,9433292489895) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (17383531/16777216:ℚ) (10578817160914,10578817160921) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (11976597/16777216:ℚ) (5861151547712,5861151547736) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw297,pw0,![pw426,pw427,pw428,pw428]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw308.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110 : Fin 3 → ℚ := ![(-253651/524288:ℚ), (569749/1048576:ℚ), (-10063199/8388608:ℚ)]

private def mixed_100110 : ℚ := (537291/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 2 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt96 pt94 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw109,pw44,pw81] (by decide +kernel) (gx:=gap41Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def pw429 := cornerPower qLo qHi (15288999/16777216:ℚ) (8631003158027,8631003158038) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (16168281/16777216:ℚ) (9430870185121,9430870185128) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (11094695/16777216:ℚ) (5191986538772,5191986538798) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (13191847/16777216:ℚ) (6831361462313,6831361462334) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw297,pw341,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (15446583/16777216:ℚ) (8772425732623,8772425732634) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (13913545/16777216:ℚ) (7433116184658,7433116184676) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (9155127/16777216:ℚ) (3828836848219,3828836848246) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (13349431/16777216:ℚ) (6961152588023,6961152588043) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw310,pw297,![pw433,pw434,pw435,pw436]⟩

private def pw437 := cornerPower qLo qHi (32652127/33554432:ℚ) (9577155894503,9577155894509) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (30262433/33554432:ℚ) (8490254162629,8490254162641) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (20069215/33554432:ℚ) (4427977990026,4427977990053) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (24263519/33554432:ℚ) (5981959321846,5981959321869) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw310,pw341,![pw437,pw438,pw439,pw440]⟩

private def shift_10011100 : Fin 3 → ℚ := ![(-7889/2097152:ℚ), (360271/2097152:ℚ), (-14087389/16777216:ℚ)]

private def mixed_10011100 : ℚ := (69/4096:ℚ)

private def form_10011100 : CornerBilinear := cornerBilinearOf 2 shift_10011100 mixed_10011100

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100) (cross:=mixed_10011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100) (ps:=profiles) box_10011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt98 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw117,pw17,pw108] (by decide +kernel) (gx:=gap45Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_10011101 : RayRectangle := box_1001110.half true true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011101) (main:=2) ![(494319/1048576:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001111) (main:=2) ![(345901/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw441 := cornerPower qLo qHi (238137/262144:ℚ) (8587888354474,8587888354486) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (89543/262144:ℚ) (1822224442920,1822224442944) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (41529/262144:ℚ) (539176947754,539176947768) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw441,pw442,pw443,pw441]⟩

private def shift_101000 : Fin 3 → ℚ := ![(-576181/4194304:ℚ), (313463/2097152:ℚ), (-14985057/16777216:ℚ)]

private def mixed_101000 : ℚ := (-38815/524288:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt89 pt10 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw16,pw118,pw109] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half true false

private def pw444 := cornerPower qLo qHi (106963/131072:ℚ) (7245782503648,7245782503666) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (73261/131072:ℚ) (3977220742796,3977220742823) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (41427/131072:ℚ) (1611238562992,1611238563015) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (123347/131072:ℚ) (9082106142165,9082106142174) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw3,pw251,![pw444,pw445,pw446,pw447]⟩

private def pw448 := cornerPower qLo qHi (32164041/33554432:ℚ) (9351246887361,9351246887368) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (13973303/33554432:ℚ) (2494593145494,2494593145520) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (6998217/33554432:ℚ) (833713793309,833713793326) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (27969737/33554432:ℚ) (7493599412291,7493599412308) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw15,pw251,![pw448,pw449,pw450,pw451]⟩

private def shift_1010010 : Fin 3 → ℚ := ![(-787015/4194304:ℚ), (481249/2097152:ℚ), (-15320629/16777216:ℚ)]

private def mixed_1010010 : ℚ := (33301/262144:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt102 pt101 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw19,pw46,pw133] (by decide +kernel) (gx:=gap3Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half true true

private def box_10100110 : RayRectangle := box_1010011.half false false

private def pw452 := cornerPower qLo qHi (3742093/4194304:ℚ) (8345887244381,8345887244394) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (2025075/4194304:ℚ) (3153588854652,3153588854680) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (1120653/4194304:ℚ) (1234574581001,1234574581021) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw251,pw251,![pw452,pw453,pw454,pw452]⟩

private def pw455 := cornerPower qLo qHi (31662673/33554432:ℚ) (9121269220304,9121269220312) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (18668975/33554432:ℚ) (3948407077736,3948407077763) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (10691153/33554432:ℚ) (1631957904116,1631957904139) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (27468369/33554432:ℚ) (7281817406900,7281817406919) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw251,pw3,![pw455,pw456,pw457,pw458]⟩

private def shift_10100110 : Fin 3 → ℚ := ![(-409787/524288:ℚ), (1553307/2097152:ℚ), (-19190641/16777216:ℚ)]

private def mixed_10100110 : ℚ := (98507/65536:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt91 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw31,pw32,pw117] (by decide +kernel) (gx:=gap34Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half false true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def pw459 := cornerPower qLo qHi (15521719/16777216:ℚ) (8840154217118,8840154217129) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (7546953/16777216:ℚ) (2819032177723,2819032177750) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (3987383/16777216:ℚ) (1025493167361,1025493167379) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (14473143/16777216:ℚ) (7912495808720,7912495808736) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw275,pw251,![pw459,pw460,pw461,pw462]⟩

private def pw463 := cornerPower qLo qHi (32758335/33554432:ℚ) (9626577185896,9626577185901) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (17573313/33554432:ℚ) (3587484072046,3587484072073) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (9689663/33554432:ℚ) (1396387321313,1396387321335) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (26466879/33554432:ℚ) (6865530740748,6865530740768) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw275,pw3,![pw463,pw464,pw465,pw466]⟩

private def shift_101001110 : Fin 3 → ℚ := ![(-45607/524288:ℚ), (437415/2097152:ℚ), (-14820481/16777216:ℚ)]

private def mixed_101001110 : ℚ := (1379/16384:ℚ)

private def form_101001110 : CornerBilinear := cornerBilinearOf 2 shift_101001110 mixed_101001110

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110) (cross:=mixed_101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110) (ps:=profiles) box_101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw19,pw46,pw67] (by decide +kernel) (gx:=gap38Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001111) (main:=2) ![(14263/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 false check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 true check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw467 := cornerPower qLo qHi (7137227/8388608:ℚ) (7741023965163,7741023965179) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (2299957/8388608:ℚ) (1286169872113,1286169872134) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (845771/8388608:ℚ) (263441715441,263441715450) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (8185803/8388608:ℚ) (9619534336965,9619534336971) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw467,pw468,pw469,pw470]⟩

private def pw471 := cornerPower qLo qHi (31260187/33554432:ℚ) (8938182468414,8938182468424) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (6488549/33554432:ℚ) (739549264407,739549264423) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (1900059/33554432:ℚ) (105579357608,105579357614) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw471,pw472,pw473,pw471]⟩

private def shift_10101000 : Fin 3 → ℚ := ![(-154701/524288:ℚ), (274693/1048576:ℚ), (-3911621/4194304:ℚ)]

private def mixed_10101000 : ℚ := (4677/262144:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt108 pt14 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw118,pw66,pw265] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def pw474 := cornerPower qLo qHi (32825213/33554432:ℚ) (9657745371405,9657745371410) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (9117827/33554432:ℚ) (1268047222846,1268047222867) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (3465085/33554432:ℚ) (273633910552,273633910562) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (28630909/33554432:ℚ) (7776294463933,7776294463949) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw474,pw475,pw476,pw477]⟩

private def shift_10101001 : Fin 3 → ℚ := ![(-981729/2097152:ℚ), (56233/131072:ℚ), (-7998413/8388608:ℚ)]

private def mixed_10101001 : ℚ := (183801/131072:ℚ)

private def form_10101001 : CornerBilinear := cornerBilinearOf 2 shift_10101001 mixed_10101001

private theorem check_10101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001) (cross:=mixed_10101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001) (ps:=profiles) box_10101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt101 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw46,pw45,pw81] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def box_1010101000 : RayRectangle := box_101010100.half true false

private def pw478 := cornerPower qLo qHi (30333115/33554432:ℚ) (8521705647505,8521705647518) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (5318469/33554432:ℚ) (539620241395,539620241408) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (972987/33554432:ℚ) (36550534906,36550534910) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (32430267/33554432:ℚ) (9474222017993,9474222017999) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw42,pw65,![pw478,pw479,pw480,pw481]⟩

private def pw482 := cornerPower qLo qHi (1963651/2097152:ℚ) (9009995745382,9009995745391) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (133501/2097152:ℚ) (127102593186,127102593193) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (2429/2097152:ℚ) (221936794,221936797) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (2094723/2097152:ℚ) (9981648590509,9981648590512) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw65,pw7,![pw482,pw483,pw484,pw485]⟩

private def pw486 := cornerPower qLo qHi (31898187/33554432:ℚ) (9229036333706,9229036333714) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (3753397/33554432:ℚ) (310588186091,310588186101) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (440907/33554432:ℚ) (10424301366,10424301370) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw486,pw487,pw488,pw486]⟩

private def shift_1010101000 : Fin 3 → ℚ := ![(-41381/65536:ℚ), (714405/1048576:ℚ), (-127749/131072:ℚ)]

private def mixed_1010101000 : ℚ := (2275/1024:ℚ)

private def form_1010101000 : CornerBilinear := cornerBilinearOf 2 shift_1010101000 mixed_1010101000

private theorem check_1010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101000) (cross:=mixed_1010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101000) (ps:=profiles) box_1010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt111 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw45,pw146,pw133] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1010101001 : RayRectangle := box_101010100.half true true

private def pw489 := cornerPower qLo qHi (32553127/33554432:ℚ) (9531173264821,9531173264827) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (5195609/33554432:ℚ) (519996703274,519996703287) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (1095847/33554432:ℚ) (44131203755,44131203760) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (30455975/33554432:ℚ) (8576476930785,8576476930797) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw65,pw42,![pw489,pw490,pw491,pw492]⟩

private def shift_1010101001 : Fin 3 → ℚ := ![(-197157/262144:ℚ), (83221/131072:ℚ), (-16303235/16777216:ℚ)]

private def mixed_1010101001 : ℚ := (68033/16384:ℚ)

private def form_1010101001 : CornerBilinear := cornerBilinearOf 2 shift_1010101001 mixed_1010101001

private theorem check_1010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101001) (cross:=mixed_1010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101001) (ps:=profiles) box_1010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt109 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw76,pw77,pw117] (by decide +kernel) (gx:=gap12Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_split box_101010100 true check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half true false

private def box_101010101000 : RayRectangle := box_10101010100.half false false

private def pw493 := cornerPower qLo qHi (15765899/16777216:ℚ) (9061585247013,9061585247022) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (1535605/16777216:ℚ) (226001301923,226001301932) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (37259/16777216:ℚ) (622758855,622758858) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (16290187/16777216:ℚ) (9543820559229,9543820559235) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw65,pw131,![pw493,pw494,pw495,pw496]⟩

private def pw497 := cornerPower qLo qHi (32176059/33554432:ℚ) (9356785456278,9356785456285) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (1378373/33554432:ℚ) (63479678813,63479678818) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (329797/33554432:ℚ) (6579345944,6579345948) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (33224635/33554432:ℚ) (9844666967354,9844666967358) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw131,pw7,![pw497,pw498,pw499,pw500]⟩

private def pw501 := cornerPower qLo qHi (4057097/4194304:ℚ) (9486499496330,9486499496337) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (268279/4194304:ℚ) (128067435803,128067435810) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (6135/4194304:ℚ) (321274638,321274641) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw131,pw131,![pw501,pw502,pw503,pw501]⟩

private def shift_101010101000 : Fin 3 → ℚ := ![(-233355/524288:ℚ), (19059/131072:ℚ), (-8078243/8388608:ℚ)]

private def mixed_101010101000 : ℚ := (-167335/16384:ℚ)

private def form_101010101000 : CornerBilinear := cornerBilinearOf 2 shift_101010101000 mixed_101010101000

private theorem check_101010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101000) (cross:=mixed_101010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101000) (ps:=profiles) box_101010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw147,pw146,pw81] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_101010101001 : RayRectangle := box_10101010100.half false true

private def box_1010101010010 : RayRectangle := box_101010101001.half true false

private def pw504 := cornerPower qLo qHi (32339423/33554432:ℚ) (9432192716577,9432192716583) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (1739297/33554432:ℚ) (91775553593,91775553599) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (166433/33554432:ℚ) (2225549990,2225549993) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (32863711/33554432:ℚ) (9675704046069,9675704046074) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw131,pw145,![pw504,pw505,pw506,pw507]⟩

private def pw508 := cornerPower qLo qHi (33002609/33554432:ℚ) (9740599933149,9740599933154) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (1076111/33554432:ℚ) (42878136143,42878136148) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (551823/33554432:ℚ) (14876679211,14876679215) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (32478321/33554432:ℚ) (9496482251095,9496482251101) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw7,pw145,![pw508,pw509,pw510,pw511]⟩

private def shift_1010101010010 : Fin 3 → ℚ := ![(-62641/524288:ℚ), (22523/262144:ℚ), (-3996443/4194304:ℚ)]

private def mixed_1010101010010 : ℚ := (-76257/8192:ℚ)

private def form_1010101010010 : CornerBilinear := cornerBilinearOf 2 shift_1010101010010 mixed_1010101010010

private theorem check_1010101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010010) (cross:=mixed_1010101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010010) (ps:=profiles) box_1010101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt118 pt15 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw146,pw81] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1010101010011 : RayRectangle := box_101010101001.half true true

private def pw512 := cornerPower qLo qHi (33317879/33554432:ℚ) (9888493478523,9888493478527) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (1285129/33554432:ℚ) (56809387686,56809387691) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (236553/33554432:ℚ) (3885471456,3885471459) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (32269303/33554432:ℚ) (9399798632153,9399798632160) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw7,pw131,![pw512,pw513,pw514,pw515]⟩

private def shift_1010101010011 : Fin 3 → ℚ := ![(59019/524288:ℚ), (-26563/131072:ℚ), (-15910123/16777216:ℚ)]

private def mixed_1010101010011 : ℚ := (-197917/8192:ℚ)

private def form_1010101010011 : CornerBilinear := cornerBilinearOf 2 shift_1010101010011 mixed_1010101010011

private theorem check_1010101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010011) (cross:=mixed_1010101010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010011) (ps:=profiles) box_1010101010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt117 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw147,pw146,pw81] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_101010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101001 :=
  adaptiveCornerCheck_split box_101010101001 true check_1010101010010 check_1010101010011

private theorem check_10101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_split box_10101010100 false check_101010101000 check_101010101001

private def box_10101010101 : RayRectangle := box_1010101010.half true true

private def box_101010101010 : RayRectangle := box_10101010101.half false false

private def pw516 := cornerPower qLo qHi (16328065/16777216:ℚ) (9579016889619,9579016889625) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (1497727/16777216:ℚ) (217229637266,217229637275) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (75137/16777216:ℚ) (1892933683,1892933686) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (15803777/16777216:ℚ) (9096115235962,9096115235971) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw131,pw65,![pw516,pw517,pw518,pw519]⟩

private def shift_101010101010 : Fin 3 → ℚ := ![(-567725/524288:ℚ), (491969/524288:ℚ), (-16572219/16777216:ℚ)]

private def mixed_101010101010 : ℚ := (167035/16384:ℚ)

private def form_101010101010 : CornerBilinear := cornerBilinearOf 2 shift_101010101010 mixed_101010101010

private theorem check_101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101010) (cross:=mixed_101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101010) (ps:=profiles) box_101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt113 pt117 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw66,pw146,pw81] (by decide +kernel) (gx:=gap14Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_101010101011 : RayRectangle := box_10101010101.half false true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def pw520 := cornerPower qLo qHi (32856047/33554432:ℚ) (9672127936338,9672127936344) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (1746961/33554432:ℚ) (92417334457,92417334463) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (174097/33554432:ℚ) (2390156271,2390156274) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (32331759/33554432:ℚ) (9428650094853,9428650094859) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw145,pw131,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower qLo qHi (16536587/16777216:ℚ) (9773630589264,9773630589269) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (1289205/16777216:ℚ) (171285695024,171285695032) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (21515/16777216:ℚ) (260808926,260808929) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (15750155/16777216:ℚ) (9047247113161,9047247113170) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw145,pw65,![pw524,pw525,pw526,pw527]⟩

private def shift_1010101010110 : Fin 3 → ℚ := ![(-59677/131072:ℚ), (72347/131072:ℚ), (-8121601/8388608:ℚ)]

private def mixed_1010101010110 : ℚ := (-17773/8192:ℚ)

private def form_1010101010110 : CornerBilinear := cornerBilinearOf 2 shift_1010101010110 mixed_1010101010110

private theorem check_1010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010110) (cross:=mixed_1010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010110) (ps:=profiles) box_1010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw147,pw146,pw117] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1010101010111 : RayRectangle := box_101010101011.half false true

private def box_10101010101110 : RayRectangle := box_1010101010111.half false false

private def pw528 := cornerPower qLo qHi (33073873/33554432:ℚ) (9773957989431,9773957989436) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (1529135/33554432:ℚ) (74831311801,74831311807) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (218415/33554432:ℚ) (3423979164,3423979167) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (32287441/33554432:ℚ) (9408174093526,9408174093533) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw156,pw131,![pw528,pw529,pw530,pw531]⟩

private def pw532 := cornerPower qLo qHi (16650325/16777216:ℚ) (9880390099500,9880390099504) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (1175467/16777216:ℚ) (147960505920,147960505927) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (4181/16777216:ℚ) (19439412,19439415) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (15732821/16777216:ℚ) (9031470653041,9031470653050) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw156,pw65,![pw532,pw533,pw534,pw535]⟩

private def shift_10101010101110 : Fin 3 → ℚ := ![(-4819/8192:ℚ), (287861/524288:ℚ), (-2034757/2097152:ℚ)]

private def mixed_10101010101110 : ℚ := (-4825/2048:ℚ)

private def form_10101010101110 : CornerBilinear := cornerBilinearOf 2 shift_10101010101110 mixed_10101010101110

private theorem check_10101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010101110) (cross:=mixed_10101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010101110) (ps:=profiles) box_10101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt123 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw147,pw146,pw117] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_10101010101111 : RayRectangle := box_1010101010111.half false true

private def box_101010101011110 : RayRectangle := box_10101010101111.half true false

private def pw536 := cornerPower qLo qHi (33255945/33554432:ℚ) (9859375269426,9859375269430) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (1871351/33554432:ℚ) (103062223454,103062223461) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (36343/33554432:ℚ) (199555887,199555890) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (31945225/33554432:ℚ) (9250616034985,9250616034993) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw156,pw184,![pw536,pw537,pw538,pw539]⟩

private def pw540 := cornerPower qLo qHi (4182965/4194304:ℚ) (9957185568653,9957185568656) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (207947/4194304:ℚ) (85523987573,85523987579) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (11339/4194304:ℚ) (850513750,850513753) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (3986357/4194304:ℚ) (9225674754318,9225674754326) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw7,pw184,![pw540,pw541,pw542,pw543]⟩

private def shift_101010101011110 : Fin 3 → ℚ := ![(-46349/32768:ℚ), (116303/262144:ℚ), (-16248981/16777216:ℚ)]

private def mixed_101010101011110 : ℚ := (36231/2048:ℚ)

private def form_101010101011110 : CornerBilinear := cornerBilinearOf 2 shift_101010101011110 mixed_101010101011110

private theorem check_101010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101011110) (cross:=mixed_101010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101011110) (ps:=profiles) box_101010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt126 pt120 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw146,pw117] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_101010101011111 : RayRectangle := box_10101010101111.half true true

private theorem check_101010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010101011111) (main:=2) ![(0:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(121/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101111 :=
  adaptiveCornerCheck_split box_10101010101111 true check_101010101011110 check_101010101011111

private theorem check_1010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010111 :=
  adaptiveCornerCheck_split box_1010101010111 false check_10101010101110 check_10101010101111

private theorem check_101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101011 :=
  adaptiveCornerCheck_split box_101010101011 false check_1010101010110 check_1010101010111

private theorem check_10101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101 :=
  adaptiveCornerCheck_split box_10101010101 false check_101010101010 check_101010101011

private theorem check_1010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010 :=
  adaptiveCornerCheck_split box_1010101010 true check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def pw544 := cornerPower qLo qHi (16616239/16777216:ℚ) (9848350563416,9848350563420) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (2258129/16777216:ℚ) (416431325833,416431325845) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (363311/16777216:ℚ) (23010331618,23010331622) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (15043375/16777216:ℚ) (8412266312032,8412266312045) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw131,pw42,![pw544,pw545,pw546,pw547]⟩

private def shift_10101010110 : Fin 3 → ℚ := ![(-312247/524288:ℚ), (137705/262144:ℚ), (-16139101/16777216:ℚ)]

private def mixed_10101010110 : ℚ := (307/128:ℚ)

private def form_10101010110 : CornerBilinear := cornerBilinearOf 2 shift_10101010110 mixed_10101010110

private theorem check_10101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010110) (cross:=mixed_10101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010110) (ps:=profiles) box_10101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt114 pt121 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw132,pw77,pw117] (by decide +kernel) (gx:=gap14Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private def box_101010101110 : RayRectangle := box_10101010111.half false false

private def box_1010101011100 : RayRectangle := box_101010101110.half true false

private def pw548 := cornerPower qLo qHi (4115257/4194304:ℚ) (9702944479086,9702944479091) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (472263/4194304:ℚ) (313834825173,313834825183) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (52025/4194304:ℚ) (9513749288,9513749291) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (3853113/4194304:ℚ) (8741723183594,8741723183605) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw131,pw197,![pw548,pw549,pw550,pw551]⟩

private def pw552 := cornerPower qLo qHi (8323811/8388608:ℚ) (9877847980993,9877847980997) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (851229/8388608:ℚ) (266141334544,266141334553) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (66275/8388608:ℚ) (4654464008,4654464012) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (7668451/8388608:ℚ) (8673903579348,8673903579359) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw145,pw197,![pw552,pw553,pw554,pw555]⟩

private def shift_1010101011100 : Fin 3 → ℚ := ![(-60653/65536:ℚ), (173037/262144:ℚ), (-8178287/8388608:ℚ)]

private def mixed_1010101011100 : ℚ := (2741/512:ℚ)

private def form_1010101011100 : CornerBilinear := cornerBilinearOf 2 shift_1010101011100 mixed_1010101011100

private theorem check_1010101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011100) (cross:=mixed_1010101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011100) (ps:=profiles) box_1010101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt129 pt123 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw66,pw146,pw117] (by decide +kernel) (gx:=gap19Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1010101011101 : RayRectangle := box_101010101110.half true true

private theorem check_1010101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101011101) (main:=2) ![(1351/1048576:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101110 :=
  adaptiveCornerCheck_split box_101010101110 true check_1010101011100 check_1010101011101

private def box_101010101111 : RayRectangle := box_10101010111.half false true

private theorem check_101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010101111) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010111 :=
  adaptiveCornerCheck_split box_10101010111 false check_101010101110 check_101010101111

private theorem check_1010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011 :=
  adaptiveCornerCheck_split box_1010101011 false check_10101010110 check_10101010111

private theorem check_101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101 :=
  adaptiveCornerCheck_split box_101010101 true check_1010101010 check_1010101011

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_split box_10101010 false check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw556 := cornerPower qLo qHi (32031563/33554432:ℚ) (9290273844207,9290273844215) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (7814325/33554432:ℚ) (992986017256,992986017274) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (2671435/33554432:ℚ) (181183165525,181183165533) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (29934411/33554432:ℚ) (8344856403151,8344856403164) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw42,pw214,![pw556,pw557,pw558,pw559]⟩

private def pw560 := cornerPower qLo qHi (16639097/16777216:ℚ) (9869831967215,9869831967219) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (3283847/16777216:ℚ) (753897748660,753897748676) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (910457/16777216:ℚ) (98694427030,98694427037) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (14541945/16777216:ℚ) (7972195724317,7972195724332) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw65,pw214,![pw560,pw561,pw562,pw563]⟩

private def shift_1010101100 : Fin 3 → ℚ := ![(-168491/524288:ℚ), (184909/524288:ℚ), (-15711335/16777216:ℚ)]

private def mixed_1010101100 : ℚ := (46309/65536:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt131 pt114 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw43,pw147,pw98] (by decide +kernel) (gx:=gap12Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101101) (main:=2) ![(97/8192:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010111) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw564 := cornerPower qLo qHi (1977559/2097152:ℚ) (9111349961043,9111349961052) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (643881/2097152:ℚ) (1538837342022,1538837342044) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (273623/2097152:ℚ) (396402726439,396402726451) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (1846487/2097152:ℚ) (8172924380129,8172924380143) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw214,pw15,![pw564,pw565,pw566,pw567]⟩

private def pw568 := cornerPower qLo qHi (33300347/33554432:ℚ) (9880247610334,9880247610338) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (12836997/33554432:ℚ) (2180803932844,2180803932869) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (6037371/33554432:ℚ) (659717827370,659717827385) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (27008891/33554432:ℚ) (7089704891381,7089704891401) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw214,pw251,![pw568,pw569,pw570,pw571]⟩

private def shift_101011000 : Fin 3 → ℚ := ![(-39259/262144:ℚ), (507055/2097152:ℚ), (-7580879/8388608:ℚ)]

private def mixed_101011000 : ℚ := (11551/65536:ℚ)

private def form_101011000 : CornerBilinear := cornerBilinearOf 2 shift_101011000 mixed_101011000

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000) (cross:=mixed_101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000) (ps:=profiles) box_101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt103 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw274,pw76,pw98] (by decide +kernel) (gx:=gap28Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011001) (main:=2) ![(4705/131072:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101101) (main:=2) ![(4705/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010111) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def box_1011000 : RayRectangle := box_101100.half false false

private def box_10110000 : RayRectangle := box_1011000.half true false

private def pw572 := cornerPower qLo qHi (7812317/8388608:ℚ) (8933234634314,8933234634324) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (5819171/8388608:ℚ) (5600958286946,5600958286971) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (3618013/8388608:ℚ) (2637183491914,2637183491940) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (6763741/8388608:ℚ) (7108882898071,7108882898090) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw3,pw310,![pw572,pw573,pw574,pw575]⟩

private def pw576 := cornerPower qLo qHi (16698031/16777216:ℚ) (9925296373114,9925296373118) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (10564945/16777216:ℚ) (4804587122855,4804587122882) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (6212271/16777216:ℚ) (2070794569446,2070794569471) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (12503727/16777216:ℚ) (6275254348724,6275254348747) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw251,pw310,![pw576,pw577,pw578,pw579]⟩

private def shift_10110000 : Fin 3 → ℚ := ![(-29153/524288:ℚ), (403945/2097152:ℚ), (-14593193/16777216:ℚ)]

private def mixed_10110000 : ℚ := (6697/131072:ℚ)

private def form_10110000 : CornerBilinear := cornerBilinearOf 2 shift_10110000 mixed_10110000

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000) (cross:=mixed_10110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000) (ps:=profiles) box_10110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt135 pt105 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw99,pw274,pw67] (by decide +kernel) (gx:=gap34Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_10110001 : RayRectangle := box_1011000.half true true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10110001) (main:=2) ![(109149/524288:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 true check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half false true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011001) (main:=2) ![(14263/131072:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 false check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half true true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101101) (main:=2) ![(14263/131072:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10111) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def box_110000000000000 : RayRectangle := box_11000000000000.half true false

private def pw580 := cornerPower qLo qHi (32887187/33554432:ℚ) (9686661251024,9686661251030) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (929389/33554432:ℚ) (33988962705,33988962709) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (667245/33554432:ℚ) (20102148203,20102148207) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (32625043/33554432:ℚ) (9564568046516,9564568046522) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw7,pw156,![pw580,pw581,pw582,pw583]⟩

private def pw584 := cornerPower qLo qHi (33152459/33554432:ℚ) (9810792185987,9810792185991) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (664117/33554432:ℚ) (19952990184,19952990187) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (926261/33554432:ℚ) (33807829449,33807829454) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (32366027/33554432:ℚ) (9444494010633,9444494010640) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw145,pw156,![pw584,pw585,pw586,pw587]⟩

private def gap58Cap : ℚ := 4*(pw182.cert.values.hi)

private theorem gap58 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_uniform pw182 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000000 : Fin 3 → ℚ := ![(1657/65536:ℚ), (6873/131072:ℚ), (-3996443/4194304:ℚ)]

private def mixed_110000000000000 : ℚ := (-2439/512:ℚ)

private def form_110000000000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000 mixed_110000000000000

private theorem check_110000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000) (cross:=mixed_110000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000) (ps:=profiles) box_110000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt137 pt31 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw81] (by decide +kernel) (gx:=gap15Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_110000000000001 : RayRectangle := box_11000000000000.half true true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half false false

private def pw588 := cornerPower qLo qHi (4127521/4194304:ℚ) (9748815239723,9748815239727) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (99551/4194304:ℚ) (26610148103,26610148108) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (4061985/4194304:ℚ) (9504620980778,9504620980784) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw156,pw156,![pw588,pw589,pw589,pw590]⟩

private def pw591 := cornerPower qLo qHi (16572199/16777216:ℚ) (9807011545726,9807011545731) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (467161/16777216:ℚ) (34275343364,34275343369) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (336089/16777216:ℚ) (20338209273,20338209277) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (16178983/16777216:ℚ) (9440766099269,9440766099276) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw156,pw145,![pw591,pw592,pw593,pw594]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw183.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000010 : Fin 3 → ℚ := ![(6899/131072:ℚ), (7825/65536:ℚ), (-15994549/16777216:ℚ)]

private def mixed_1100000000000010 : ℚ := (-1101/128:ℚ)

private def form_1100000000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000010 mixed_1100000000000010

private theorem check_1100000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000010) (cross:=mixed_1100000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000010) (ps:=profiles) box_1100000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt119 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw146,pw81] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_1100000000000011 : RayRectangle := box_110000000000001.half false true

private def pw595 := cornerPower qLo qHi (33328419/33554432:ℚ) (9893452004205,9893452004208) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (750301/33554432:ℚ) (24210102182,24210102186) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (32279843/33554432:ℚ) (9404665281468,9404665281474) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw145,pw145,![pw595,pw596,pw596,pw597]⟩

private def shift_1100000000000011 : Fin 3 → ℚ := ![(50511/131072:ℚ), (14643/32768:ℚ), (-16038161/16777216:ℚ)]

private def mixed_1100000000000011 : ℚ := (-25865/512:ℚ)

private def form_1100000000000011 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000011 mixed_1100000000000011

private theorem check_1100000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000011) (cross:=mixed_1100000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000011) (ps:=profiles) box_1100000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt140 pt138 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap59Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_110000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 false check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 true check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def box_110000000000010 : RayRectangle := box_11000000000001.half false false

private def box_1100000000000100 : RayRectangle := box_110000000000010.half false false

private def pw598 := cornerPower qLo qHi (33074621/33554432:ℚ) (9774308344880,9774308344884) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (1004099/33554432:ℚ) (38420178386,38420178390) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (610883/33554432:ℚ) (17478137650,17478137654) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (32419261/33554432:ℚ) (9469126381714,9469126381720) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw182,pw145,![pw598,pw599,pw600,pw601]⟩

private def pw602 := cornerPower qLo qHi (8350623/8388608:ℚ) (9928325396630,9928325396633) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (300129/8388608:ℚ) (50996323195,50996323200) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (70753/8388608:ℚ) (5162676127,5162676131) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (8055711/8388608:ℚ) (9378358134537,9378358134544) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw182,pw131,![pw602,pw603,pw604,pw605]⟩

private def pw606 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap60Cap : ℚ := 4*(pw606.cert.values.hi)

private theorem gap60 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_uniform pw606 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000100 : Fin 3 → ℚ := ![(6125/65536:ℚ), (-26563/131072:ℚ), (-15910123/16777216:ℚ)]

private def mixed_1100000000000100 : ℚ := (-12601/1024:ℚ)

private def form_1100000000000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000100 mixed_1100000000000100

private theorem check_1100000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000100) (cross:=mixed_1100000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000100) (ps:=profiles) box_1100000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt120 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw146,pw117] (by decide +kernel) (gx:=gap60Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100000000000101 : RayRectangle := box_110000000000010.half false true

private def pw607 := cornerPower qLo qHi (33484133/33554432:ℚ) (9966814224882,9966814224886) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (1118875/33554432:ℚ) (45610054976,45610054980) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (332443/33554432:ℚ) (6663207257,6663207260) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (32173413/33554432:ℚ) (9355565927067,9355565927074) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw156,pw131,![pw607,pw608,pw609,pw610]⟩

private def pw611 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap61Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw611.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw611 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000101 : Fin 3 → ℚ := ![(7623/65536:ℚ), (-53863/262144:ℚ), (-15911621/16777216:ℚ)]

private def mixed_1100000000000101 : ℚ := (-1483/128:ℚ)

private def form_1100000000000101 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000101 mixed_1100000000000101

private theorem check_1100000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000101) (cross:=mixed_1100000000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000101) (ps:=profiles) box_1100000000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt143 pt140 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw146,pw117] (by decide +kernel) (gx:=gap61Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_110000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010 :=
  adaptiveCornerCheck_split box_110000000000010 false check_1100000000000100 check_1100000000000101

private def box_110000000000011 : RayRectangle := box_11000000000001.half false true

private def box_1100000000000110 : RayRectangle := box_110000000000011.half true false

private def pw612 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (33339333/33554432:ℚ) (9898587444350,9898587444354) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (1001531/33554432:ℚ) (38264556113,38264556118) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (477243/33554432:ℚ) (11818378564,11818378568) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (32290757/33554432:ℚ) (9409705598030,9409705598036) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw156,pw612,![pw613,pw614,pw615,pw616]⟩

private def pw617 := cornerPower qLo qHi (16762967/16777216:ℚ) (9986542153372,9986542153375) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (407465/16777216:ℚ) (27597685037,27597685041) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (276393/16777216:ℚ) (14917848469,14917848473) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (16107607/16777216:ℚ) (9374838671614,9374838671621) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw145,pw612,![pw617,pw618,pw619,pw620]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw161.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000110 : Fin 3 → ℚ := ![(-47789/131072:ℚ), (-61283/131072:ℚ), (-15798451/16777216:ℚ)]

private def mixed_1100000000000110 : ℚ := (-645/256:ℚ)

private def form_1100000000000110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000110 mixed_1100000000000110

private theorem check_1100000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000110) (cross:=mixed_1100000000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000110) (ps:=profiles) box_1100000000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt145 pt141 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap59Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_1100000000000111 : RayRectangle := box_110000000000011.half true true

private def box_11000000000001110 : RayRectangle := box_1100000000000111.half false false

private def box_110000000000011100 : RayRectangle := box_11000000000001110.half true false

private def pw621 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (33434317/33554432:ℚ) (9943322435912,9943322435916) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (1037619/33554432:ℚ) (40472788835,40472788840) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (382259/33554432:ℚ) (8313737018,8313737022) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (32254669/33554432:ℚ) (9393043195974,9393043195981) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw156,pw621,![pw622,pw623,pw624,pw625]⟩

private def pw626 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (16727605/16777216:ℚ) (9953172481145,9953172481148) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (442827/16777216:ℚ) (31489023574,31489023578) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (246219/16777216:ℚ) (12420308798,12420308802) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (16137781/16777216:ℚ) (9402688497080,9402688497087) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw626,pw612,![pw627,pw628,pw629,pw630]⟩

private def pw631 := cornerPower qLo qHi (4188797/4194304:ℚ) (9979197893114,9979197893117) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (120195/4194304:ℚ) (35872517070,35872517074) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (54659/4194304:ℚ) (10288415690,10288415693) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (4024957/4194304:ℚ) (9367663799112,9367663799119) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw626,pw621,![pw631,pw632,pw633,pw634]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw183.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw635 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap64Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw635.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw635 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011100 : Fin 3 → ℚ := ![(-289249/65536:ℚ), (-27271/16384:ℚ), (-15282643/16777216:ℚ)]

private def mixed_110000000000011100 : ℚ := (19909/128:ℚ)

private def form_110000000000011100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011100 mixed_110000000000011100

private theorem check_110000000000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011100) (cross:=mixed_110000000000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011100) (ps:=profiles) box_110000000000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt147 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_110000000000011101 : RayRectangle := box_11000000000001110.half true true

private def box_1100000000000111010 : RayRectangle := box_110000000000011101.half false false

private def pw636 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (33472689/33554432:ℚ) (9961415754434,9961415754437) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (999247/33554432:ℚ) (38126340371,38126340376) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (409423/33554432:ℚ) (9269390403,9269390406) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (32227505/33554432:ℚ) (9380508337282,9380508337289) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw636,pw621,![pw637,pw638,pw639,pw640]⟩

private def pw641 := cornerPower qLo qHi (33523875/33554432:ℚ) (9985570073858,9985570073862) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (1079133/33554432:ℚ) (43069142890,43069142895) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (358237/33554432:ℚ) (7501023065,7501023068) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (32147619/33554432:ℚ) (9343680665149,9343680665156) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw636,pw131,![pw641,pw642,pw643,pw644]⟩

private def pw645 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw183.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw646 := cornerPower (2-qHi) (2-qLo) (256/7:ℚ) (44541261777816,44541261779528) (by decide +kernel)

private def gap66Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (1/32:ℚ) pw646.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw646 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000111010 : Fin 3 → ℚ := ![(1993/16384:ℚ), (1325/4096:ℚ), (-16193261/16777216:ℚ)]

private def mixed_1100000000000111010 : ℚ := (-685/64:ℚ)

private def form_1100000000000111010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000111010 mixed_1100000000000111010

private theorem check_1100000000000111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000111010) (cross:=mixed_1100000000000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000111010) (ps:=profiles) box_1100000000000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt144 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw146,pw117] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_1100000000000111011 : RayRectangle := box_110000000000011101.half false true

private def box_11000000000001110110 : RayRectangle := box_1100000000000111011.half true false

private def pw647 := cornerPower qLo qHi (15/512:ℚ) (37150892412,37150892417) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (4187327/4194304:ℚ) (9973647828157,9973647828160) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (129857/4194304:ℚ) (40549289514,40549289518) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (47937/4194304:ℚ) (8356418346,8356418350) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (4023487/4194304:ℚ) (9362241793276,9362241793283) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw636,pw647,![pw648,pw649,pw650,pw651]⟩

private def pw652 := cornerPower qLo qHi (2096061/2097152:ℚ) (9991755814743,9991755814746) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (62531/2097152:ℚ) (38201900452,38201900456) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (25667/2097152:ℚ) (9314249191,9314249194) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (2010045/2097152:ℚ) (9349716597617,9349716597624) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw626,pw647,![pw652,pw653,pw654,pw655]⟩

private def pw656 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap67Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (3/256:ℚ) pw656.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw656 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (15/512:ℚ) pw646.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((15/512:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw646 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001110110 : Fin 3 → ℚ := ![(4503/32768:ℚ), (5103/16384:ℚ), (-8095585/8388608:ℚ)]

private def mixed_11000000000001110110 : ℚ := (-673/64:ℚ)

private def form_11000000000001110110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001110110 mixed_11000000000001110110

private theorem check_11000000000001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001110110) (cross:=mixed_11000000000001110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001110110) (ps:=profiles) box_11000000000001110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt152 pt149 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_11000000000001110111 : RayRectangle := box_1100000000000111011.half true true

private theorem check_11000000000001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000001110111) (main:=2) ![(159/262144:ℚ), (1847/524288:ℚ), (1:ℚ)] ![(919/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111011 :=
  adaptiveCornerCheck_split box_1100000000000111011 true check_11000000000001110110 check_11000000000001110111

private theorem check_110000000000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011101 :=
  adaptiveCornerCheck_split box_110000000000011101 false check_1100000000000111010 check_1100000000000111011

private theorem check_11000000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001110 :=
  adaptiveCornerCheck_split box_11000000000001110 true check_110000000000011100 check_110000000000011101

private def box_11000000000001111 : RayRectangle := box_1100000000000111.half false true

private def box_110000000000011110 : RayRectangle := box_11000000000001111.half true false

private def box_1100000000000111100 : RayRectangle := box_110000000000011110.half false false

private def pw657 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (16745451/16777216:ℚ) (9970007868769,9970007868772) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (424981/16777216:ℚ) (29501527754,29501527758) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (261141/16777216:ℚ) (13634327837,13634327840) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (16122859/16777216:ℚ) (9388912064414,9388912064421) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw657,pw612,![pw658,pw659,pw660,pw661]⟩

private def pw662 := cornerPower qLo qHi (16773693/16777216:ℚ) (9996671986616,9996671986619) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (462275/16777216:ℚ) (33708901695,33708901699) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (232899/16777216:ℚ) (11372326125,11372326128) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (16085565/16777216:ℚ) (9354513750031,9354513750038) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw657,pw621,![pw662,pw663,pw664,pw665]⟩

private def pw666 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap69Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (7/512:ℚ) pw666.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw666 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000111100 : Fin 3 → ℚ := ![(623/4096:ℚ), (9139/32768:ℚ), (-8090147/8388608:ℚ)]

private def mixed_1100000000000111100 : ℚ := (-659/64:ℚ)

private def form_1100000000000111100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000111100 mixed_1100000000000111100

private theorem check_1100000000000111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000111100) (cross:=mixed_1100000000000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000111100) (ps:=profiles) box_1100000000000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt149 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap69Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_1100000000000111101 : RayRectangle := box_110000000000011110.half false true

private def box_11000000000001111010 : RayRectangle := box_1100000000000111101.half true false

private def box_110000000000011110100 : RayRectangle := box_11000000000001111010.half false false

private def pw667 := cornerPower qLo qHi (13/512:ℚ) (29611959643,29611959648) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (8379867/8388608:ℚ) (9983489591708,9983489591711) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (221733/8388608:ℚ) (31561072609,31561072613) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (123429/8388608:ℚ) (12471436950,12471436953) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (8052187/8388608:ℚ) (9371856504495,9371856504502) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw657,pw667,![pw668,pw669,pw670,pw671]⟩

private def pw672 := cornerPower qLo qHi (15/1024:ℚ) (12383630803,12383630807) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (8377125/8388608:ℚ) (9978312449217,9978312449220) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (208091/8388608:ℚ) (28539291469,28539291473) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (134363/8388608:ℚ) (14267311602,14267311606) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (8057637/8388608:ℚ) (9381912225815,9381912225822) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw672,pw612,![pw673,pw674,pw675,pw676]⟩

private def pw677 := cornerPower qLo qHi (33537393/33554432:ℚ) (9991952727810,9991952727813) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (869007/33554432:ℚ) (30556092314,30556092318) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (508559/33554432:ℚ) (13070905633,13070905637) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (32193905/33554432:ℚ) (9365012127527,9365012127534) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw672,pw667,![pw677,pw678,pw679,pw680]⟩

private def pw681 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def pw682 := cornerPower (2-qHi) (2-qLo) (512/7:ℚ) (59388349037068,59388349039789) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (15/1024:ℚ) pw682.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((15/1024:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw682 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap71Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (13/512:ℚ) pw635.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((13/512:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw635 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011110100 : Fin 3 → ℚ := ![(1355/8192:ℚ), (2195/8192:ℚ), (-8089729/8388608:ℚ)]

private def mixed_110000000000011110100 : ℚ := (-327/32:ℚ)

private def form_110000000000011110100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011110100 mixed_110000000000011110100

private theorem check_110000000000011110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011110100) (cross:=mixed_110000000000011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011110100) (ps:=profiles) box_110000000000011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt156 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_110000000000011110101 : RayRectangle := box_11000000000001111010.half false true

private theorem check_110000000000011110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000011110101) (main:=2) ![(609/524288:ℚ), (323/131072:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (781/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000001111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001111010 :=
  adaptiveCornerCheck_split box_11000000000001111010 false check_110000000000011110100 check_110000000000011110101

private def box_11000000000001111011 : RayRectangle := box_1100000000000111101.half true true

private theorem check_11000000000001111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000001111011) (main:=2) ![(1091/1048576:ℚ), (1469/524288:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (3513/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111101 :=
  adaptiveCornerCheck_split box_1100000000000111101 true check_11000000000001111010 check_11000000000001111011

private theorem check_110000000000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011110 :=
  adaptiveCornerCheck_split box_110000000000011110 false check_1100000000000111100 check_1100000000000111101

private def box_110000000000011111 : RayRectangle := box_11000000000001111.half true true

private theorem check_110000000000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000011111) (main:=2) ![(213/262144:ℚ), (827/262144:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001111 :=
  adaptiveCornerCheck_split box_11000000000001111 true check_110000000000011110 check_110000000000011111

private theorem check_1100000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111 :=
  adaptiveCornerCheck_split box_1100000000000111 false check_11000000000001110 check_11000000000001111

private theorem check_110000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011 :=
  adaptiveCornerCheck_split box_110000000000011 true check_1100000000000110 check_1100000000000111

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_split box_11000000000001 false check_110000000000010 check_110000000000011

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def box_1100000000001000 : RayRectangle := box_110000000000100.half true false

private def pw683 := cornerPower qLo qHi (33086645/33554432:ℚ) (9779940897939,9779940897943) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (598859/33554432:ℚ) (16936023475,16936023479) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (992075/33554432:ℚ) (37693529683,37693529688) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (32431285/33554432:ℚ) (9474693390002,9474693390009) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw145,pw182,![pw683,pw684,pw685,pw686]⟩

private def pw687 := cornerPower qLo qHi (33428361/33554432:ℚ) (9940515127556,9940515127560) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (257143/33554432:ℚ) (4434990193,4434990196) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (1174647/33554432:ℚ) (49265648328,49265648332) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (32248713/33554432:ℚ) (9390294264246,9390294264253) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw131,pw182,![pw687,pw688,pw689,pw690]⟩

private def shift_1100000000001000 : Fin 3 → ℚ := ![(-20767/131072:ℚ), (35433/65536:ℚ), (-7968805/8388608:ℚ)]

private def mixed_1100000000001000 : ℚ := (-19019/512:ℚ)

private def form_1100000000001000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001000 mixed_1100000000001000

private theorem check_1100000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001000) (cross:=mixed_1100000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001000) (ps:=profiles) box_1100000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt159 pt32 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw117] (by decide +kernel) (gx:=gap17Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_1100000000001001 : RayRectangle := box_110000000000100.half true true

private def box_11000000000010010 : RayRectangle := box_1100000000001001.half false false

private def pw691 := cornerPower qLo qHi (33205327/33554432:ℚ) (9835600809791,9835600809795) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (480177/33554432:ℚ) (11933744338,11933744341) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (1135537/33554432:ℚ) (46691261789,46691261793) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (32287823/33554432:ℚ) (9408350516678,9408350516685) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw612,pw182,![pw691,pw692,pw693,pw694]⟩

private def pw695 := cornerPower qLo qHi (33337089/33554432:ℚ) (9897531479137,9897531479141) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (479487/33554432:ℚ) (11906576138,11906576142) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (1003775/33554432:ℚ) (38400530951,38400530956) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (32288513/33554432:ℚ) (9408669189864,9408669189871) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw612,pw156,![pw695,pw696,pw697,pw698]⟩

private def shift_11000000000010010 : Fin 3 → ℚ := ![(39169/65536:ℚ), (65809/32768:ℚ), (-16138147/16777216:ℚ)]

private def mixed_11000000000010010 : ℚ := (-16487/128:ℚ)

private def form_11000000000010010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010010 mixed_11000000000010010

private theorem check_11000000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010010) (cross:=mixed_11000000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010010) (ps:=profiles) box_11000000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt138 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw117] (by decide +kernel) (gx:=gap62Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_11000000000010011 : RayRectangle := box_1100000000001001.half false true

private def pw699 := cornerPower qLo qHi (16753481/16777216:ℚ) (9977586557889,9977586557892) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (154807/16777216:ℚ) (5952691361,5952691364) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (548023/16777216:ℚ) (44143906307,44143906312) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (16098121/16777216:ℚ) (9366089638274,9366089638281) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw131,pw156,![pw699,pw700,pw701,pw702]⟩

private def gap72Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw635.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw635 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010011 : Fin 3 → ℚ := ![(-145123/131072:ℚ), (-225709/65536:ℚ), (-3866941/4194304:ℚ)]

private def mixed_11000000000010011 : ℚ := (53161/512:ℚ)

private def form_11000000000010011 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010011 mixed_11000000000010011

private theorem check_11000000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010011) (cross:=mixed_11000000000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010011) (ps:=profiles) box_11000000000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt162 pt160 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw117] (by decide +kernel) (gx:=gap72Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_1100000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001 :=
  adaptiveCornerCheck_split box_1100000000001001 false check_11000000000010010 check_11000000000010011

private theorem check_110000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100 :=
  adaptiveCornerCheck_split box_110000000000100 true check_1100000000001000 check_1100000000001001

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private def box_1100000000001010 : RayRectangle := box_110000000000101.half false false

private def box_11000000000010100 : RayRectangle := box_1100000000001010.half true false

private def pw703 := cornerPower qLo qHi (33211969/33554432:ℚ) (9838719242680,9838719242684) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (735679/33554432:ℚ) (23466573750,23466573754) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (866751/33554432:ℚ) (30430459635,30430459639) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (32294465/33554432:ℚ) (9411418257862,9411418257869) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw145,pw626,![pw703,pw704,pw705,pw706]⟩

private def pw707 := cornerPower qLo qHi (33461073/33554432:ℚ) (9955937250551,9955937250554) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (486575/33554432:ℚ) (12186746776,12186746779) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (879791/33554432:ℚ) (31159268479,31159268483) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (32281425/33554432:ℚ) (9405395820837,9405395820844) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw612,pw626,![pw707,pw708,pw709,pw710]⟩

private def shift_11000000000010100 : Fin 3 → ℚ := ![(37695/65536:ℚ), (67487/32768:ℚ), (-16144859/16777216:ℚ)]

private def mixed_11000000000010100 : ℚ := (-32237/256:ℚ)

private def form_11000000000010100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010100 mixed_11000000000010100

private theorem check_11000000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010100) (cross:=mixed_11000000000010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010100) (ps:=profiles) box_11000000000010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt164 pt162 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_11000000000010101 : RayRectangle := box_1100000000001010.half true true

private def pw711 := cornerPower qLo qHi (8383503/8388608:ℚ) (9990356214929,9990356214932) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (136177/8388608:ℚ) (14573809204,14573809208) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (201713/8388608:ℚ) (27165357891,27165357895) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (8055823/8388608:ℚ) (9378564797055,9378564797062) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw612,pw145,![pw711,pw712,pw713,pw714]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw666.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw666 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010101 : Fin 3 → ℚ := ![(-248565/131072:ℚ), (-8621/4096:ℚ), (-15326129/16777216:ℚ)]

private def mixed_11000000000010101 : ℚ := (43511/512:ℚ)

private def form_11000000000010101 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010101 mixed_11000000000010101

private theorem check_11000000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010101) (cross:=mixed_11000000000010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010101) (ps:=profiles) box_11000000000010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt141 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap62Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private theorem check_1100000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010 :=
  adaptiveCornerCheck_split box_1100000000001010 true check_11000000000010100 check_11000000000010101

private def box_1100000000001011 : RayRectangle := box_110000000000101.half false true

private def box_11000000000010110 : RayRectangle := box_1100000000001011.half true false

private def box_110000000000101100 : RayRectangle := box_11000000000010110.half false false

private def pw715 := cornerPower qLo qHi (4181721/4194304:ℚ) (9952492531820,9952492531823) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (45351/4194304:ℚ) (7653286350,7653286353) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (127271/4194304:ℚ) (39276896202,39276896207) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (4034265/4194304:ℚ) (9402022677118,9402022677125) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw621,pw156,![pw715,pw716,pw717,pw718]⟩

private def pw719 := cornerPower qLo qHi (16763103/16777216:ℚ) (9986670570567,9986670570571) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (210721/16777216:ℚ) (9704365472,9704365476) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (472865/16777216:ℚ) (34941013881,34941013886) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (16107743/16777216:ℚ) (9374964127704,9374964127711) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw621,pw626,![pw719,pw720,pw721,pw722]⟩

private def shift_110000000000101100 : Fin 3 → ℚ := ![(-154235/65536:ℚ), (-91931/16384:ℚ), (-14993279/16777216:ℚ)]

private def mixed_110000000000101100 : ℚ := (25773/128:ℚ)

private def form_110000000000101100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101100 mixed_110000000000101100

private theorem check_110000000000101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101100) (cross:=mixed_110000000000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101100) (ps:=profiles) box_110000000000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt165 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap64Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_110000000000101101 : RayRectangle := box_11000000000010110.half false true

private def box_1100000000001011010 : RayRectangle := box_110000000000101101.half true false

private def pw723 := cornerPower qLo qHi (33490357/33554432:ℚ) (9969750721401,9969750721404) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (391755/33554432:ℚ) (8643446669,8643446672) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (981579/33554432:ℚ) (37063418529,37063418533) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (32245173/33554432:ℚ) (9388660553656,9388660553663) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw621,pw636,![pw723,pw724,pw725,pw726]⟩

private def pw727 := cornerPower qLo qHi (1048283/1048576:ℚ) (9995571555540,9995571555543) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (10533/1048576:ℚ) (6810345048,6810345052) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (33061/1048576:ℚ) (41737004067,41737004072) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (1005275/1048576:ℚ) (9353439956916,9353439956924) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw131,pw636,![pw727,pw728,pw729,pw730]⟩

private def shift_1100000000001011010 : Fin 3 → ℚ := ![(9181/32768:ℚ), (3357/16384:ℚ), (-8099989/8388608:ℚ)]

private def mixed_1100000000001011010 : ℚ := (-1505/128:ℚ)

private def form_1100000000001011010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001011010 mixed_1100000000001011010

private theorem check_1100000000001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001011010) (cross:=mixed_1100000000001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001011010) (ps:=profiles) box_1100000000001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt169 pt163 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw117] (by decide +kernel) (gx:=gap66Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_1100000000001011011 : RayRectangle := box_110000000000101101.half true true

private def box_11000000000010110110 : RayRectangle := box_1100000000001011011.half false false

private def box_110000000000101101100 : RayRectangle := box_11000000000010110110.half true false

private def pw731 := cornerPower qLo qHi (11/1024:ℚ) (7574532044,7574532048) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (33508373/33554432:ℚ) (9978252508168,9978252508171) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (406507/33554432:ℚ) (9164971549,9164971552) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (963563/33554432:ℚ) (35991025663,35991025668) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (32230421/33554432:ℚ) (9381853632794,9381853632801) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw621,pw731,![pw732,pw733,pw734,pw735]⟩

private def pw736 := cornerPower qLo qHi (33518071/33554432:ℚ) (9982830121234,9982830121237) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (364041/33554432:ℚ) (7694551597,7694551600) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (1019401/33554432:ℚ) (39352310477,39352310481) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (32207351/33554432:ℚ) (9371212243743,9371212243750) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw647,pw636,![pw736,pw737,pw738,pw739]⟩

private def pw740 := cornerPower qLo qHi (8384113/8388608:ℚ) (9991508376851,9991508376854) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (94607/8388608:ℚ) (8182065138,8182065142) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (250255/8388608:ℚ) (38233617036,38233617040) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (8048241/8388608:ℚ) (9364578277540,9364578277547) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw647,pw731,![pw740,pw741,pw742,pw743]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (11/1024:ℚ) pw656.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw656 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000101101100 : Fin 3 → ℚ := ![(17/64:ℚ), (1739/8192:ℚ), (-16196085/16777216:ℚ)]

private def mixed_110000000000101101100 : ℚ := (-365/32:ℚ)

private def form_110000000000101101100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101101100 mixed_110000000000101101100

private theorem check_110000000000101101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101101100) (cross:=mixed_110000000000101101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101101100) (ps:=profiles) box_110000000000101101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt171 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap68Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_110000000000101101101 : RayRectangle := box_11000000000010110110.half true true

private def box_1100000000001011011010 : RayRectangle := box_110000000000101101101.half false false

private def pw744 := cornerPower qLo qHi (29/1024:ℚ) (35207358344,35207358348) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (16761251/16777216:ℚ) (9984921882887,9984921882890) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (196189/16777216:ℚ) (8665242897,8665242901) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (491101/16777216:ℚ) (37100709858,37100709862) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (16105891/16777216:ℚ) (9373255764174,9373255764181) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw744,pw731,![pw745,pw746,pw747,pw748]⟩

private def pw749 := cornerPower qLo qHi (33540515/33554432:ℚ) (9993427024142,9993427024146) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (407133/33554432:ℚ) (9187351129,9187351132) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (964189/33554432:ℚ) (36028092877,36028092881) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (32197027/33554432:ℚ) (9366451585183,9366451585190) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw744,pw626,![pw749,pw750,pw751,pw752]⟩

private def gap75Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (29/1024:ℚ) pw646.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((29/1024:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw646 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw753 := cornerPower (2-qHi) (2-qLo) (1024/11:ℚ) (65640268713180,65640268716355) (by decide +kernel)

private def gap76Cap : ℚ := cornerBlendUpper qHi (11/1024:ℚ) (3/256:ℚ) pw753.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((11/1024:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw753 (B:=(11/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001011011010 : Fin 3 → ℚ := ![(4235/16384:ℚ), (3591/16384:ℚ), (-8097411/8388608:ℚ)]

private def mixed_1100000000001011011010 : ℚ := (-45/4:ℚ)

private def form_1100000000001011011010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001011011010 mixed_1100000000001011011010

private theorem check_1100000000001011011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001011011010) (cross:=mixed_1100000000001011011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001011011010) (ps:=profiles) box_1100000000001011011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt168 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_1100000000001011011011 : RayRectangle := box_110000000000101101101.half false true

private theorem check_1100000000001011011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011011011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001011011011) (main:=2) ![(3499/1048576:ℚ), (741/1048576:ℚ), (1:ℚ)] ![(3919/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101101101 :=
  adaptiveCornerCheck_split box_110000000000101101101 false check_1100000000001011011010 check_1100000000001011011011

private theorem check_11000000000010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110110 :=
  adaptiveCornerCheck_split box_11000000000010110110 true check_110000000000101101100 check_110000000000101101101

private def box_11000000000010110111 : RayRectangle := box_1100000000001011011.half false true

private theorem check_11000000000010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000010110111) (main:=2) ![(1847/524288:ℚ), (159/262144:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011011 :=
  adaptiveCornerCheck_split box_1100000000001011011 false check_11000000000010110110 check_11000000000010110111

private theorem check_110000000000101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101101 :=
  adaptiveCornerCheck_split box_110000000000101101 true check_1100000000001011010 check_1100000000001011011

private theorem check_11000000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110 :=
  adaptiveCornerCheck_split box_11000000000010110 false check_110000000000101100 check_110000000000101101

private def box_11000000000010111 : RayRectangle := box_1100000000001011.half true true

private def box_110000000000101110 : RayRectangle := box_11000000000010111.half false false

private def box_1100000000001011100 : RayRectangle := box_110000000000101110.half true false

private def box_11000000000010111000 : RayRectangle := box_1100000000001011100.half false false

private def pw754 := cornerPower qLo qHi (8375241/8388608:ℚ) (9974755862323,9974755862326) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (128055/8388608:ℚ) (13220355522,13220355526) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (209975/8388608:ℚ) (28949908407,28949908411) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (8063945/8388608:ℚ) (9393555999681,9393555999688) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw612,pw657,![pw754,pw755,pw756,pw757]⟩

private def pw758 := cornerPower qLo qHi (4187133/4194304:ℚ) (9972915455725,9972915455728) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (56323/4194304:ℚ) (10789248816,10789248820) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (113667/4194304:ℚ) (32833965243,32833965247) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (4031485/4194304:ℚ) (9391755924184,9391755924191) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw667,pw626,![pw758,pw759,pw760,pw761]⟩

private def pw762 := cornerPower qLo qHi (1047859/1048576:ℚ) (9989164440015,9989164440018) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (15053/1048576:ℚ) (11993634240,11993634244) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (27341/1048576:ℚ) (30885834797,30885834801) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (1006899/1048576:ℚ) (9377400497131,9377400497138) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw667,pw657,![pw762,pw763,pw764,pw765]⟩

private def shift_11000000000010111000 : Fin 3 → ℚ := ![(-36025/32768:ℚ), (-72727/32768:ℚ), (-15618995/16777216:ℚ)]

private def mixed_11000000000010111000 : ℚ := (5467/64:ℚ)

private def form_11000000000010111000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010111000 mixed_11000000000010111000

private theorem check_11000000000010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010111000) (cross:=mixed_11000000000010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010111000) (ps:=profiles) box_11000000000010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt176 pt177 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap71Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_11000000000010111001 : RayRectangle := box_1100000000001011100.half false true

private def box_110000000000101110010 : RayRectangle := box_11000000000010111001.half true false

private def pw766 := cornerPower qLo qHi (13/1024:ℚ) (9870653213,9870653217) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (8378591/8388608:ℚ) (9981080265709,9981080265713) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (116513/8388608:ℚ) (11382156581,11382156584) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (223009/8388608:ℚ) (31849423215,31849423219) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (8059103/8388608:ℚ) (9384617801818,9384617801825) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw667,pw766,![pw767,pw768,pw769,pw770]⟩

private def pw771 := cornerPower qLo qHi (16771929/16777216:ℚ) (9995005771901,9995005771904) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (218279/16777216:ℚ) (10261801912,10261801915) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (464039/16777216:ℚ) (33913003080,33913003084) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (16100185/16777216:ℚ) (9367993029629,9367993029636) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw621,pw766,![pw771,pw772,pw773,pw774]⟩

private def pw775 := cornerPower (2-qHi) (2-qLo) (512/13:ℚ) (45932529876748,45932529878550) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (13/512:ℚ) (7/256:ℚ) pw775.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((13/512:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw775 (B:=(13/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap78Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (13/1024:ℚ) pw666.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((13/1024:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw666 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000101110010 : Fin 3 → ℚ := ![(3925/16384:ℚ), (915/4096:ℚ), (-8094157/8388608:ℚ)]

private def mixed_110000000000101110010 : ℚ := (-11:ℚ)

private def form_110000000000101110010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101110010 mixed_110000000000101110010

private theorem check_110000000000101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101110010) (cross:=mixed_110000000000101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101110010) (ps:=profiles) box_110000000000101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt177 pt179 pt168 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_110000000000101110011 : RayRectangle := box_11000000000010111001.half true true

private def box_1100000000001011100110 : RayRectangle := box_110000000000101110011.half false false

private def pw776 := cornerPower qLo qHi (27/1024:ℚ) (31437307556,31437307560) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (33529197/33554432:ℚ) (9988082727789,9988082727792) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (451219/33554432:ℚ) (10813358255,10813358258) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (909971/33554432:ℚ) (32870313228,32870313233) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (32218477/33554432:ℚ) (9376343724334,9376343724341) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw776,pw766,![pw777,pw778,pw779,pw780]⟩

private def pw781 := cornerPower qLo qHi (33546495/33554432:ℚ) (9996251172715,9996251172718) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (466689/33554432:ℚ) (11406823911,11406823915) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (892673/33554432:ℚ) (31885478448,31885478452) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (32203007/33554432:ℚ) (9369209006236,9369209006244) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw776,pw657,![pw781,pw782,pw783,pw784]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (13/512:ℚ) (27/1024:ℚ) pw775.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((13/512:ℚ):ℝ) ((27/1024:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw775 (B:=(13/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw785 := cornerPower (2-qHi) (2-qLo) (1024/13:ℚ) (61243373168978,61243373171832) (by decide +kernel)

private def gap80Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (7/512:ℚ) pw785.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw785 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001011100110 : Fin 3 → ℚ := ![(3813/16384:ℚ), (473/2048:ℚ), (-8093845/8388608:ℚ)]

private def mixed_1100000000001011100110 : ℚ := (-87/8:ℚ)

private def form_1100000000001011100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001011100110 mixed_1100000000001011100110

private theorem check_1100000000001011100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001011100110) (cross:=mixed_1100000000001011100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001011100110) (ps:=profiles) box_1100000000001011100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt179 pt178 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_1100000000001011100111 : RayRectangle := box_110000000000101110011.half false true

private theorem check_1100000000001011100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011100111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001011100111) (main:=2) ![(3121/1048576:ℚ), (969/1048576:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101110011 :=
  adaptiveCornerCheck_split box_110000000000101110011 false check_1100000000001011100110 check_1100000000001011100111

private theorem check_11000000000010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111001 :=
  adaptiveCornerCheck_split box_11000000000010111001 true check_110000000000101110010 check_110000000000101110011

private theorem check_1100000000001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011100 :=
  adaptiveCornerCheck_split box_1100000000001011100 false check_11000000000010111000 check_11000000000010111001

private def box_1100000000001011101 : RayRectangle := box_110000000000101110.half true true

private def box_11000000000010111010 : RayRectangle := box_1100000000001011101.half false false

private def box_110000000000101110100 : RayRectangle := box_11000000000010111010.half true false

private def pw786 := cornerPower qLo qHi (33517573/33554432:ℚ) (9982595038295,9982595038298) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (528379/33554432:ℚ) (13887456774,13887456777) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (823291/33554432:ℚ) (28047805754,28047805758) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (32239621/33554432:ℚ) (9386098516032,9386098516039) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw612,pw672,![pw786,pw787,pw788,pw789]⟩

private def pw790 := cornerPower qLo qHi (16774219/16777216:ℚ) (9997168848259,9997168848262) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (248757/16777216:ℚ) (12623838106,12623838109) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (428981/16777216:ℚ) (29942840376,29942840381) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (16102475/16777216:ℚ) (9370105002001,9370105002008) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw667,pw672,![pw790,pw791,pw792,pw793]⟩

private def shift_110000000000101110100 : Fin 3 → ℚ := ![(3509/16384:ℚ), (3867/16384:ℚ), (-8091111/8388608:ℚ)]

private def mixed_110000000000101110100 : ℚ := (-341/32:ℚ)

private def form_110000000000101110100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101110100 mixed_110000000000101110100

private theorem check_110000000000101110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101110100) (cross:=mixed_110000000000101110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101110100) (ps:=profiles) box_110000000000101110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt176 pt183 pt178 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap71Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_110000000000101110101 : RayRectangle := box_11000000000010111010.half true true

private def box_1100000000001011101010 : RayRectangle := box_110000000000101110101.half false false

private def pw794 := cornerPower qLo qHi (25/1024:ℚ) (27827227897,27827227901) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (16766545/16777216:ℚ) (9989920861591,9989920861594) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (256431/16777216:ℚ) (13246627924,13246627927) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (420271/16777216:ℚ) (28984989305,28984989309) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (16111185/16777216:ℚ) (9378139480042,9378139480049) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw794,pw672,![pw795,pw796,pw797,pw798]⟩

private def pw799 := cornerPower qLo qHi (33549697/33554432:ℚ) (9997763488384,9997763488387) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (529023/33554432:ℚ) (13914293949,13914293952) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (823935/33554432:ℚ) (28082587367,28082587371) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (32206209/33554432:ℚ) (9370685594627,9370685594634) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw794,pw145,![pw799,pw800,pw801,pw802]⟩

private def gap81Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (25/1024:ℚ) pw635.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((25/1024:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw635 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw803 := cornerPower (2-qHi) (2-qLo) (1024/15:ℚ) (57711902464583,57711902467185) (by decide +kernel)

private def gap82Cap : ℚ := cornerBlendUpper qHi (15/1024:ℚ) (1/64:ℚ) pw803.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((15/1024:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw803 (B:=(15/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001011101010 : Fin 3 → ℚ := ![(3387/16384:ℚ), (3977/16384:ℚ), (-4045461/4194304:ℚ)]

private def mixed_1100000000001011101010 : ℚ := (-21/2:ℚ)

private def form_1100000000001011101010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001011101010 mixed_1100000000001011101010

private theorem check_1100000000001011101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001011101010) (cross:=mixed_1100000000001011101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001011101010) (ps:=profiles) box_1100000000001011101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt166 pt185 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private def box_1100000000001011101011 : RayRectangle := box_110000000000101110101.half false true

private theorem check_1100000000001011101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011101011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001011101011) (main:=2) ![(2759/1048576:ℚ), (609/524288:ℚ), (1:ℚ)] ![(781/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101110101 :=
  adaptiveCornerCheck_split box_110000000000101110101 false check_1100000000001011101010 check_1100000000001011101011

private theorem check_11000000000010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111010 :=
  adaptiveCornerCheck_split box_11000000000010111010 true check_110000000000101110100 check_110000000000101110101

private def box_11000000000010111011 : RayRectangle := box_1100000000001011101.half false true

private theorem check_11000000000010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000010111011) (main:=2) ![(1469/524288:ℚ), (1091/1048576:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011101 :=
  adaptiveCornerCheck_split box_1100000000001011101 false check_11000000000010111010 check_11000000000010111011

private theorem check_110000000000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101110 :=
  adaptiveCornerCheck_split box_110000000000101110 true check_1100000000001011100 check_1100000000001011101

private def box_110000000000101111 : RayRectangle := box_11000000000010111.half false true

private theorem check_110000000000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000101111) (main:=2) ![(827/262144:ℚ), (213/262144:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111 :=
  adaptiveCornerCheck_split box_11000000000010111 false check_110000000000101110 check_110000000000101111

private theorem check_1100000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011 :=
  adaptiveCornerCheck_split box_1100000000001011 true check_11000000000010110 check_11000000000010111

private theorem check_110000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101 :=
  adaptiveCornerCheck_split box_110000000000101 false check_1100000000001010 check_1100000000001011

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def box_110000000000110 : RayRectangle := box_11000000000011.half false false

private def box_1100000000001100 : RayRectangle := box_110000000000110.half true false

private def box_11000000000011000 : RayRectangle := box_1100000000001100.half false false

private def box_110000000000110000 : RayRectangle := box_11000000000011000.half true false

private def pw804 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (16731665/16777216:ℚ) (9957001642070,9957001642073) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (373231/16777216:ℚ) (24014060995,24014060999) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (307695/16777216:ℚ) (17682960715,17682960718) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (16141841/16777216:ℚ) (9406438099414,9406438099420) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw145,pw804,![pw805,pw806,pw807,pw808]⟩

private def pw809 := cornerPower qLo qHi (33460531/33554432:ℚ) (9955681651929,9955681651932) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (618189/33554432:ℚ) (17810605605,17810605608) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (749261/33554432:ℚ) (24156935778,24156935782) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (32280883/33554432:ℚ) (9405145532550,9405145532557) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw804,pw145,![pw809,pw810,pw811,pw812]⟩

private def pw813 := cornerPower qLo qHi (16765545/16777216:ℚ) (9988976518332,9988976518335) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (339351/16777216:ℚ) (20651964395,20651964399) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (16110185/16777216:ℚ) (9377216907956,9377216907963) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw804,pw804,![pw813,pw814,pw814,pw815]⟩

private def gap83Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw161.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110000 : Fin 3 → ℚ := ![(-20249/4096:ℚ), (-326783/65536:ℚ), (-14453479/16777216:ℚ)]

private def mixed_110000000000110000 : ℚ := (2011/8:ℚ)

private def form_110000000000110000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110000 mixed_110000000000110000

private theorem check_110000000000110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110000) (cross:=mixed_110000000000110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110000) (ps:=profiles) box_110000000000110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt187 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap83Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_110000000000110001 : RayRectangle := box_11000000000011000.half true true

private def box_1100000000001100010 : RayRectangle := box_110000000000110001.half false false

private def box_11000000000011000100 : RayRectangle := box_1100000000001100010.half true false

private def pw816 := cornerPower qLo qHi (11/512:ℚ) (22723596135,22723596139) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (33496071/33554432:ℚ) (9972446879911,9972446879914) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (779257/33554432:ℚ) (25707605517,25707605521) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (582649/33554432:ℚ) (16215208485,16215208489) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (32250887/33554432:ℚ) (9391297617605,9391297617612) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw145,pw816,![pw817,pw818,pw819,pw820]⟩

private def pw821 := cornerPower qLo qHi (9/512:ℚ) (16532833861,16532833865) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (16749325/16777216:ℚ) (9973663872620,9973663872624) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (355571/16777216:ℚ) (22238217268,22238217272) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (322803/16777216:ℚ) (19078724714,19078724718) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (16126733/16777216:ℚ) (9392487939525,9392487939532) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw821,pw804,![pw822,pw823,pw824,pw825]⟩

private def pw826 := cornerPower qLo qHi (33529803/33554432:ℚ) (9988368850868,9988368850871) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (745525/33554432:ℚ) (23966301801,23966301805) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (614453/33554432:ℚ) (17640305745,17640305748) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (32219083/33554432:ℚ) (9376623250532,9376623250539) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw821,pw816,![pw826,pw827,pw828,pw829]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (9/512:ℚ) pw161.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw830 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap85Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (11/512:ℚ) pw830.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw830 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011000100 : Fin 3 → ℚ := ![(-9/16:ℚ), (-12677/32768:ℚ), (-996819/1048576:ℚ)]

private def mixed_11000000000011000100 : ℚ := (397/16:ℚ)

private def form_11000000000011000100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011000100 mixed_11000000000011000100

private theorem check_11000000000011000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011000100) (cross:=mixed_11000000000011000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011000100) (ps:=profiles) box_11000000000011000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt187 pt190 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap84Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_11000000000011000101 : RayRectangle := box_1100000000001100010.half true true

private def box_110000000000110001010 : RayRectangle := box_11000000000011000101.half false false

private def pw831 := cornerPower qLo qHi (17/1024:ℚ) (15100900715,15100900719) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (16756509/16777216:ℚ) (9980444926708,9980444926712) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (381155/16777216:ℚ) (24827138619,24827138623) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (299235/16777216:ℚ) (16918590443,16918590446) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (16117533/16777216:ℚ) (9383996748852,9383996748859) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw831,pw816,![pw832,pw833,pw834,pw835]⟩

private def pw836 := cornerPower qLo qHi (33543205/33554432:ℚ) (9994697382290,9994697382293) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (797659/33554432:ℚ) (26676428854,26676428858) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (568283/33554432:ℚ) (15586113450,15586113454) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (32199717/33554432:ℚ) (9367691926482,9367691926489) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw831,pw612,![pw836,pw837,pw838,pw839]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (17/1024:ℚ) pw161.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((17/1024:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw840 := cornerPower (2-qHi) (2-qLo) (512/11:ℚ) (49230201534901,49230201536920) (by decide +kernel)

private def gap87Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (3/128:ℚ) pw840.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw840 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110001010 : Fin 3 → ℚ := ![(3001/16384:ℚ), (8089/32768:ℚ), (-8088117/8388608:ℚ)]

private def mixed_110000000000110001010 : ℚ := (-81/8:ℚ)

private def form_110000000000110001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110001010 mixed_110000000000110001010

private theorem check_110000000000110001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110001010) (cross:=mixed_110000000000110001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110001010) (ps:=profiles) box_110000000000110001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt190 pt146 pt193 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap86Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_110000000000110001011 : RayRectangle := box_11000000000011000101.half false true

private theorem check_110000000000110001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000110001011) (main:=2) ![(93/65536:ℚ), (2249/1048576:ℚ), (1:ℚ)] ![(873/524288:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000101 :=
  adaptiveCornerCheck_split box_11000000000011000101 false check_110000000000110001010 check_110000000000110001011

private theorem check_1100000000001100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100010 :=
  adaptiveCornerCheck_split box_1100000000001100010 true check_11000000000011000100 check_11000000000011000101

private def box_1100000000001100011 : RayRectangle := box_110000000000110001.half false true

private def box_11000000000011000110 : RayRectangle := box_1100000000001100011.half true false

private def box_110000000000110001100 : RayRectangle := box_11000000000011000110.half false false

private def pw841 := cornerPower qLo qHi (19/1024:ℚ) (18012083763,18012083767) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (33514951/33554432:ℚ) (9981357346159,9981357346162) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (694841/33554432:ℚ) (21435715412,21435715416) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (662073/33554432:ℚ) (19855744130,19855744134) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (32236999/33554432:ℚ) (9384888652104,9384888652111) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw841,pw804,![pw842,pw843,pw844,pw845]⟩

private def pw846 := cornerPower qLo qHi (33546425/33554432:ℚ) (9996218112416,9996218112419) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (728903/33554432:ℚ) (23124924331,23124924335) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (630599/33554432:ℚ) (18380617207,18380617211) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (32202937/33554432:ℚ) (9369176727000,9369176727007) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw841,pw816,![pw846,pw847,pw848,pw849]⟩

private def pw850 := cornerPower (2-qHi) (2-qLo) (512/9:ℚ) (53505965434068,53505965436376) (by decide +kernel)

private def gap88Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (19/1024:ℚ) pw850.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((19/1024:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw850 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110001100 : Fin 3 → ℚ := ![(3293/16384:ℚ), (7393/32768:ℚ), (-8087133/8388608:ℚ)]

private def mixed_110000000000110001100 : ℚ := (-321/32:ℚ)

private def form_110000000000110001100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110001100 mixed_110000000000110001100

private theorem check_110000000000110001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110001100) (cross:=mixed_110000000000110001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110001100) (ps:=profiles) box_110000000000110001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt191 pt192 pt195 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap88Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_110000000000110001101 : RayRectangle := box_11000000000011000110.half false true

private theorem check_110000000000110001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110001101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000110001101) (main:=2) ![(889/524288:ℚ), (965/524288:ℚ), (1:ℚ)] ![(1031/524288:ℚ), (1199/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000110 :=
  adaptiveCornerCheck_split box_11000000000011000110 false check_110000000000110001100 check_110000000000110001101

private def box_11000000000011000111 : RayRectangle := box_1100000000001100011.half true true

private theorem check_11000000000011000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000011000111) (main:=2) ![(1631/1048576:ℚ), (2249/1048576:ℚ), (1:ℚ)] ![(1031/524288:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100011 :=
  adaptiveCornerCheck_split box_1100000000001100011 true check_11000000000011000110 check_11000000000011000111

private theorem check_110000000000110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110001 :=
  adaptiveCornerCheck_split box_110000000000110001 false check_1100000000001100010 check_1100000000001100011

private theorem check_11000000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000 :=
  adaptiveCornerCheck_split box_11000000000011000 true check_110000000000110000 check_110000000000110001

private def box_11000000000011001 : RayRectangle := box_1100000000001100.half false true

private def box_110000000000110010 : RayRectangle := box_11000000000011001.half true false

private def box_1100000000001100100 : RayRectangle := box_110000000000110010.half false false

private def box_11000000000011001000 : RayRectangle := box_1100000000001100100.half true false

private def pw851 := cornerPower qLo qHi (4187585/4194304:ℚ) (9974621838739,9974621838742) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (80447/4194304:ℚ) (18983730522,18983730526) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (88639/4194304:ℚ) (22137687246,22137687250) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (4031937/4194304:ℚ) (9393424912962,9393424912969) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw804,pw821,![pw851,pw852,pw853,pw854]⟩

private def pw855 := cornerPower qLo qHi (33502145/33554432:ℚ) (9975313199916,9975313199919) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (576575/33554432:ℚ) (15948104003,15948104007) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (773183/33554432:ℚ) (25390734588,25390734592) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (32256961/33554432:ℚ) (9394101124581,9394101124588) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw816,pw145,![pw855,pw856,pw857,pw858]⟩

private def pw859 := cornerPower qLo qHi (33533859/33554432:ℚ) (9990283970343,9990283970347) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (610397/33554432:ℚ) (17456103754,17456103758) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (741469/33554432:ℚ) (23759971214,23759971218) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (32223139/33554432:ℚ) (9378494217926,9378494217933) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw816,pw821,![pw859,pw860,pw861,pw862]⟩

private def shift_11000000000011001000 : Fin 3 → ℚ := ![(-38163/16384:ℚ), (-91731/32768:ℚ), (-15271183/16777216:ℚ)]

private def mixed_11000000000011001000 : ℚ := (8435/64:ℚ)

private def form_11000000000011001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011001000 mixed_11000000000011001000

private theorem check_11000000000011001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011001000) (cross:=mixed_11000000000011001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011001000) (ps:=profiles) box_11000000000011001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt188 pt197 pt198 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap85Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_11000000000011001001 : RayRectangle := box_1100000000001100100.half true true

private def box_110000000000110010010 : RayRectangle := box_11000000000011001001.half false false

private def pw863 := cornerPower qLo qHi (21/1024:ℚ) (21108406672,21108406676) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (16758675/16777216:ℚ) (9982489770894,9982489770897) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (313453/16777216:ℚ) (18210299430,18210299434) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (362605/16777216:ℚ) (22939500997,22939501001) (by decide +kernel)

private def pw867 := cornerPower qLo qHi (16119699/16777216:ℚ) (9385995615373,9385995615380) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw863,pw821,![pw864,pw865,pw866,pw867]⟩

private def pw868 := cornerPower qLo qHi (33548083/33554432:ℚ) (9997001180051,9997001180054) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (661709/33554432:ℚ) (19838444739,19838444743) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (694477/33554432:ℚ) (21417920069,21417920073) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (32204595/33554432:ℚ) (9369941294804,9369941294811) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw863,pw804,![pw868,pw869,pw870,pw871]⟩

private def gap89Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (21/1024:ℚ) pw830.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((21/1024:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw830 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap90Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (5/256:ℚ) pw850.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw850 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110010010 : Fin 3 → ℚ := ![(2621/16384:ℚ), (4409/16384:ℚ), (-8087257/8388608:ℚ)]

private def mixed_110000000000110010010 : ℚ := (-323/32:ℚ)

private def form_110000000000110010010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110010010 mixed_110000000000110010010

private theorem check_110000000000110010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110010010) (cross:=mixed_110000000000110010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110010010) (ps:=profiles) box_110000000000110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt197 pt189 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap89Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_110000000000110010011 : RayRectangle := box_11000000000011001001.half false true

private theorem check_110000000000110010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110010011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000110010011) (main:=2) ![⟨(21910507968,21910507972),
    (1029286115898,1029286115944),
    (1057680111100,1057680111146)⟩,⟨(18012083763,18012083767),
    (940534548644,940534548688),
    (1000325106974,1000325107019)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9380426680690,9380426680697),
    (9757991327097,9757991327104),
    (9775418349975,9775418349982)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011001001 :=
  adaptiveCornerCheck_split box_11000000000011001001 false check_110000000000110010010 check_110000000000110010011

private theorem check_1100000000001100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100100 :=
  adaptiveCornerCheck_split box_1100000000001100100 true check_11000000000011001000 check_11000000000011001001

private def box_1100000000001100101 : RayRectangle := box_110000000000110010.half false true

private def box_11000000000011001010 : RayRectangle := box_1100000000001100101.half true false

private def box_110000000000110010100 : RayRectangle := box_11000000000011001010.half true false

private def pw872 := cornerPower qLo qHi (33518085/33554432:ℚ) (9982836730020,9982836730024) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (593403/33554432:ℚ) (16692118901,16692118905) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (757243/33554432:ℚ) (24566091420,24566091424) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (32240133/33554432:ℚ) (9386334773829,9386334773836) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw816,pw831,![pw872,pw873,pw874,pw875]⟩

private def pw876 := cornerPower qLo qHi (33550283/33554432:ℚ) (9998040267350,9998040267353) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (561205/33554432:ℚ) (15279553793,15279553796) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (790581/33554432:ℚ) (26302223515,26302223519) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (32206795/33554432:ℚ) (9370955835278,9370955835285) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw612,pw831,![pw876,pw877,pw878,pw879]⟩

private def shift_110000000000110010100 : Fin 3 → ℚ := ![(6197/32768:ℚ), (4085/16384:ℚ), (-2022201/2097152:ℚ)]

private def mixed_110000000000110010100 : ℚ := (-331/32:ℚ)

private def form_110000000000110010100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110010100 mixed_110000000000110010100

private theorem check_110000000000110010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110010100) (cross:=mixed_110000000000110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110010100) (ps:=profiles) box_110000000000110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt198 pt202 pt166 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw146,pw117] (by decide +kernel) (gx:=gap87Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_110000000000110010101 : RayRectangle := box_11000000000011001010.half true true

private theorem check_110000000000110010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110010101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000110010101) (main:=2) ![⟨(24382319006,24382319010),
    (1057680111100,1057680111146),
    (1112907909340,1112907909388)⟩,⟨(15810883800,15810883804),
    (909607196120,909607196163),
    (940534548644,940534548688)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9380426680690,9380426680697),
    (9757991327097,9757991327104),
    (9775418349975,9775418349982)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011001010 :=
  adaptiveCornerCheck_split box_11000000000011001010 true check_110000000000110010100 check_110000000000110010101

private def box_11000000000011001011 : RayRectangle := box_1100000000001100101.half true true

private theorem check_11000000000011001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000011001011) (main:=2) ![(2249/1048576:ℚ), (1631/1048576:ℚ), (1:ℚ)] ![(43/16384:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100101 :=
  adaptiveCornerCheck_split box_1100000000001100101 true check_11000000000011001010 check_11000000000011001011

private theorem check_110000000000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110010 :=
  adaptiveCornerCheck_split box_110000000000110010 false check_1100000000001100100 check_1100000000001100101

private def box_110000000000110011 : RayRectangle := box_11000000000011001.half true true

private theorem check_110000000000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000110011) (main:=2) ![(965/524288:ℚ), (965/524288:ℚ), (1:ℚ)] ![(43/16384:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011001 :=
  adaptiveCornerCheck_split box_11000000000011001 true check_110000000000110010 check_110000000000110011

private theorem check_1100000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100 :=
  adaptiveCornerCheck_split box_1100000000001100 false check_11000000000011000 check_11000000000011001

private def box_1100000000001101 : RayRectangle := box_110000000000110.half true true

private theorem check_1100000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001101) (main:=2) ![(1351/1048576:ℚ), (323/131072:ℚ), (1:ℚ)] ![(43/16384:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110 :=
  adaptiveCornerCheck_split box_110000000000110 true check_1100000000001100 check_1100000000001101

private def box_110000000000111 : RayRectangle := box_11000000000011.half false true

private theorem check_110000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000111) (main:=2) ![(323/131072:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_split box_11000000000011 false check_110000000000110 check_110000000000111

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def box_1100000000010 : RayRectangle := box_110000000001.half true false

private def box_11000000000100 : RayRectangle := box_1100000000010.half true false

private def box_110000000001000 : RayRectangle := box_11000000000100.half false false

private def box_1100000000010000 : RayRectangle := box_110000000001000.half true false

private def box_11000000000100000 : RayRectangle := box_1100000000010000.half false false

private def box_110000000001000000 : RayRectangle := box_11000000000100000.half true false

private def pw880 := cornerPower qLo qHi (33387801/33554432:ℚ) (9921405308742,9921405308745) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (232167/33554432:ℚ) (3771908893,3771908896) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (1215207/33554432:ℚ) (51988959802,51988959807) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (32273689/33554432:ℚ) (9401823673281,9401823673288) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw131,pw606,![pw880,pw881,pw882,pw883]⟩

private def pw884 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (16714657/16777216:ℚ) (9940964296086,9940964296089) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (62559/16777216:ℚ) (1415889492,1415889495) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (717919/16777216:ℚ) (67725133846,67725133852) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (16059297/16777216:ℚ) (9330313304038,9330313304046) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw884,pw7,![pw885,pw886,pw887,pw888]⟩

private def pw889 := cornerPower qLo qHi (523039/524288:ℚ) (9962268097564,9962268097567) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (2273/524288:ℚ) (1797961532,1797961535) (by decide +kernel)

private def pw891 := cornerPower qLo qHi (21729/524288:ℚ) (64378597643,64378597648) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (501535/524288:ℚ) (9320943555135,9320943555143) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw884,pw606,![pw889,pw890,pw891,pw892]⟩

private def gap91Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw146.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap92Cap : ℚ := 4*(pw645.cert.values.hi)

private theorem gap92 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_uniform pw645 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001000000 : Fin 3 → ℚ := ![(5985/32768:ℚ), (-114599/32768:ℚ), (-8058219/8388608:ℚ)]

private def mixed_110000000001000000 : ℚ := (20437/256:ℚ)

private def form_110000000001000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000001000000 mixed_110000000001000000

private theorem check_110000000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001000000) (cross:=mixed_110000000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001000000) (ps:=profiles) box_110000000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt204 pt205 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw117] (by decide +kernel) (gx:=gap91Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

private def box_110000000001000001 : RayRectangle := box_11000000000100000.half true true

private def pw893 := cornerPower qLo qHi (33518649/33554432:ℚ) (9983102971062,9983102971065) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (166855/33554432:ℚ) (2234500571,2234500574) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (1346503/33554432:ℚ) (61169143831,61169143836) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (32076857/33554432:ℚ) (9311103859835,9311103859842) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw884,pw182,![pw893,pw894,pw895,pw896]⟩

private def pw897 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap93Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw897.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw897 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001000001 : Fin 3 → ℚ := ![(23985/65536:ℚ), (1645/8192:ℚ), (-16237617/16777216:ℚ)]

private def mixed_110000000001000001 : ℚ := (-3593/256:ℚ)

private def form_110000000001000001 : CornerBilinear := cornerBilinearOf 2 shift_110000000001000001 mixed_110000000001000001

private theorem check_110000000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001000001) (cross:=mixed_110000000001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001000001) (ps:=profiles) box_110000000001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt204 pt160 pt206 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw117] (by decide +kernel) (gx:=gap91Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private theorem check_11000000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100000 :=
  adaptiveCornerCheck_split box_11000000000100000 true check_110000000001000000 check_110000000001000001

private def box_11000000000100001 : RayRectangle := box_1100000000010000.half false true

private theorem check_11000000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000100001) (main:=2) ![⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(508052633,508052636),
    (0,0),
    (390184423104,390184423130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9297418971281,9297418971289),
    (9699741024425,9699741024433),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010000 :=
  adaptiveCornerCheck_split box_1100000000010000 false check_11000000000100000 check_11000000000100001

private def box_1100000000010001 : RayRectangle := box_110000000001000.half true true

private def box_11000000000100010 : RayRectangle := box_1100000000010001.half false false

private def box_110000000001000100 : RayRectangle := box_11000000000100010.half false false

private def box_1100000000010001000 : RayRectangle := box_110000000001000100.half true false

private def pw898 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (4183509/4194304:ℚ) (9959238085736,9959238085739) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (35371/4194304:ℚ) (5161404025,5161404028) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (141867/4194304:ℚ) (46652100178,46652100183) (by decide +kernel)

private def pw902 := cornerPower qLo qHi (4027861/4194304:ℚ) (9378378431674,9378378431681) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw131,pw898,![pw899,pw900,pw901,pw902]⟩

private def pw903 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (8368803/8388608:ℚ) (9962605834772,9962605834775) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (52573/8388608:ℚ) (3224356777,3224356781) (by decide +kernel)

private def pw906 := cornerPower qLo qHi (314717/8388608:ℚ) (54980475905,54980475910) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (8041123/8388608:ℚ) (9351454711615,9351454711622) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw903,pw182,![pw904,pw905,pw906,pw907]⟩

private def pw908 := cornerPower qLo qHi (16758299/16777216:ℚ) (9982134791469,9982134791472) (by decide +kernel)

private def pw909 := cornerPower qLo qHi (117221/16777216:ℚ) (3830658144,3830658147) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (608741/16777216:ℚ) (52143307065,52143307070) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (16070171/16777216:ℚ) (9340328605130,9340328605137) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw903,pw898,![pw908,pw909,pw910,pw911]⟩

private def gap94Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw146.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap95Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw611.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw611 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000010001000 : Fin 3 → ℚ := ![(22035/65536:ℚ), (6457/32768:ℚ), (-16223715/16777216:ℚ)]

private def mixed_1100000000010001000 : ℚ := (-1675/128:ℚ)

private def form_1100000000010001000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010001000 mixed_1100000000010001000

private theorem check_1100000000010001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010001000) (cross:=mixed_1100000000010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010001000) (ps:=profiles) box_1100000000010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt208 pt209 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw117] (by decide +kernel) (gx:=gap94Cap) (gy:=gap95Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) hp (by decide +kernel) hx hy)

private def box_1100000000010001001 : RayRectangle := box_110000000001000100.half true true

private def box_11000000000100010010 : RayRectangle := box_1100000000010001001.half false false

private def pw912 := cornerPower qLo qHi (17/512:ℚ) (45302702149,45302702154) (by decide +kernel)

private def pw913 := cornerPower qLo qHi (130831/131072:ℚ) (9970873223027,9970873223031) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (1009/131072:ℚ) (4466769318,4466769321) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (4593/131072:ℚ) (49342847661,49342847666) (by decide +kernel)

private def pw916 := cornerPower qLo qHi (125711/131072:ℚ) (9359531224845,9359531224853) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw912,pw898,![pw913,pw914,pw915,pw916]⟩

private def pw917 := cornerPower qLo qHi (16766213/16777216:ℚ) (9989607335975,9989607335979) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (142075/16777216:ℚ) (5195617483,5195617486) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (568059/16777216:ℚ) (46729131712,46729131717) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (16078085/16777216:ℚ) (9347620144761,9347620144768) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw912,pw156,![pw917,pw918,pw919,pw920]⟩

private def gap96Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (17/512:ℚ) pw146.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((17/512:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw921 := cornerPower (2-qHi) (2-qLo) (512/3:ℚ) (84416125864086,84416125868715) (by decide +kernel)

private def gap97Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (1/128:ℚ) pw921.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw921 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000100010010 : Fin 3 → ℚ := ![(1313/4096:ℚ), (3339/16384:ℚ), (-8108981/8388608:ℚ)]

private def mixed_11000000000100010010 : ℚ := (-25/2:ℚ)

private def form_11000000000100010010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000100010010 mixed_11000000000100010010

private theorem check_11000000000100010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000100010010) (cross:=mixed_11000000000100010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000100010010) (ps:=profiles) box_11000000000100010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt208 pt163 pt211 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw77,pw117] (by decide +kernel) (gx:=gap96Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_11000000000100010011 : RayRectangle := box_1100000000010001001.half false true

private theorem check_11000000000100010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100010011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000100010011) (main:=2) ![(4513/1048576:ℚ), (281/1048576:ℚ), (1:ℚ)] ![(2615/524288:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000010001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010001001 :=
  adaptiveCornerCheck_split box_1100000000010001001 false check_11000000000100010010 check_11000000000100010011

private theorem check_110000000001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000100 :=
  adaptiveCornerCheck_split box_110000000001000100 true check_1100000000010001000 check_1100000000010001001

private def box_110000000001000101 : RayRectangle := box_11000000000100010.half false true

private theorem check_110000000001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000001000101) (main:=2) ![(4945/1048576:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100010 :=
  adaptiveCornerCheck_split box_11000000000100010 false check_110000000001000100 check_110000000001000101

private def box_11000000000100011 : RayRectangle := box_1100000000010001.half false true

private theorem check_11000000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000100011) (main:=2) ![(5853/1048576:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010001 :=
  adaptiveCornerCheck_split box_1100000000010001 false check_11000000000100010 check_11000000000100011

private theorem check_110000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000 :=
  adaptiveCornerCheck_split box_110000000001000 true check_1100000000010000 check_1100000000010001

private def box_110000000001001 : RayRectangle := box_11000000000100.half false true

private theorem check_110000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000001001) (main:=2) ![(1959/262144:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100 :=
  adaptiveCornerCheck_split box_11000000000100 false check_110000000001000 check_110000000001001

private def box_11000000000101 : RayRectangle := box_1100000000010.half true true

private theorem check_11000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000101) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9535302314482,9535302314493),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_split box_1100000000010 true check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half true true

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000011) (main:=2) ![(1/256:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 true check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def box_1100000000100 : RayRectangle := box_110000000010.half false false

private def box_11000000001000 : RayRectangle := box_1100000000100.half false false

private def box_110000000010000 : RayRectangle := box_11000000001000.half true false

private def box_1100000000100000 : RayRectangle := box_110000000010000.half false false

private def box_11000000001000000 : RayRectangle := box_1100000000100000.half true false

private def pw922 := cornerPower qLo qHi (16698611/16777216:ℚ) (9925842796928,9925842796931) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (733965/16777216:ℚ) (70139934948,70139934954) (by decide +kernel)

private def pw924 := cornerPower qLo qHi (78605/16777216:ℚ) (2033268972,2033268975) (by decide +kernel)

private def pw925 := cornerPower qLo qHi (16043251/16777216:ℚ) (9315541670576,9315541670583) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw7,pw884,![pw922,pw923,pw924,pw925]⟩

private def pw926 := cornerPower qLo qHi (2092999/2097152:ℚ) (9968631097266,9968631097269) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (86073/2097152:ℚ) (63391743578,63391743583) (by decide +kernel)

private def pw928 := cornerPower qLo qHi (12345/2097152:ℚ) (2919534469,2919534473) (by decide +kernel)

private def pw929 := cornerPower qLo qHi (2002887/2097152:ℚ) (9296999614348,9296999614356) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw182,pw884,![pw926,pw927,pw928,pw929]⟩

private def shift_11000000001000000 : Fin 3 → ℚ := ![(5519/65536:ℚ), (51729/131072:ℚ), (-16223291/16777216:ℚ)]

private def mixed_11000000001000000 : ℚ := (-6149/512:ℚ)

private def form_11000000001000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000000 mixed_11000000001000000

private theorem check_11000000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000000) (cross:=mixed_11000000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000000) (ps:=profiles) box_11000000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt213 pt143 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw146,pw117] (by decide +kernel) (gx:=gap60Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_11000000001000001 : RayRectangle := box_1100000000100000.half true true

private theorem check_11000000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001000001) (main:=2) ![(0:ℚ), (5853/1048576:ℚ), (1:ℚ)] ![(81/524288:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100000 :=
  adaptiveCornerCheck_split box_1100000000100000 true check_11000000001000000 check_11000000001000001

private def box_1100000000100001 : RayRectangle := box_110000000010000.half false true

private def box_11000000001000010 : RayRectangle := box_1100000000100001.half true false

private def box_110000000010000100 : RayRectangle := box_11000000001000010.half true false

private def pw930 := cornerPower qLo qHi (8361673/8388608:ℚ) (9949156218984,9949156218987) (by decide +kernel)

private def pw931 := cornerPower qLo qHi (321847/8388608:ℚ) (56967742684,56967742689) (by decide +kernel)

private def pw932 := cornerPower qLo qHi (59703/8388608:ℚ) (3944445407,3944445411) (by decide +kernel)

private def pw933 := cornerPower qLo qHi (8033993/8388608:ℚ) (9338315832034,9338315832041) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw182,pw903,![pw930,pw931,pw932,pw933]⟩

private def pw934 := cornerPower qLo qHi (33531219/33554432:ℚ) (9989037427478,9989037427481) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (1202861/33554432:ℚ) (51154295418,51154295423) (by decide +kernel)

private def pw936 := cornerPower qLo qHi (285357/33554432:ℚ) (5230640591,5230640594) (by decide +kernel)

private def pw937 := cornerPower qLo qHi (32089427/33554432:ℚ) (9316887661651,9316887661658) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw156,pw903,![pw934,pw935,pw936,pw937]⟩

private def shift_110000000010000100 : Fin 3 → ℚ := ![(6983/65536:ℚ), (12111/32768:ℚ), (-16213123/16777216:ℚ)]

private def mixed_110000000010000100 : ℚ := (-1443/128:ℚ)

private def form_110000000010000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000100 mixed_110000000010000100

private theorem check_110000000010000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000100) (cross:=mixed_110000000010000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000100) (ps:=profiles) box_110000000010000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt215 pt144 pt216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw146,pw117] (by decide +kernel) (gx:=gap61Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private def box_110000000010000101 : RayRectangle := box_11000000001000010.half true true

private theorem check_110000000010000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010000101) (main:=2) ![(147/1048576:ℚ), (4945/1048576:ℚ), (1:ℚ)] ![(121/262144:ℚ), (6179/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000010 :=
  adaptiveCornerCheck_split box_11000000001000010 true check_110000000010000100 check_110000000010000101

private def box_11000000001000011 : RayRectangle := box_1100000000100001.half true true

private theorem check_11000000001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001000011) (main:=2) ![(147/1048576:ℚ), (5853/1048576:ℚ), (1:ℚ)] ![(121/262144:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001 :=
  adaptiveCornerCheck_split box_1100000000100001 true check_11000000001000010 check_11000000001000011

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_split box_110000000010000 false check_1100000000100000 check_1100000000100001

private def box_110000000010001 : RayRectangle := box_11000000001000.half true true

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010001) (main:=2) ![(0:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(121/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 true check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half false true

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001001) (main:=2) ![(445/1048576:ℚ), (1/256:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 false check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half false true

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000101) (main:=2) ![(1351/1048576:ℚ), (1/256:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 false check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000011) (main:=2) ![(1/256:ℚ), (1/256:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000001) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000001) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100001) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110001) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11001) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1101) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_111) (main:=2) ![(345901/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)], ![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)], ![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)], ![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)], ![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]]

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


end HlawkaLowerHigh10QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)], ![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)], ![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)], ![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)], ![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh10QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

