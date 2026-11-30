-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g32
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:47:43.058562+00:00
-- url     : https://prove2.me/submissions/0b477eba-beb1-4385-abf8-987f102e628a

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

namespace HlawkaExplicitHighZeroBox10100101Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)]⟩,
  ⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩,
  ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)]⟩,
  ⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩,
  ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)],![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half false false

private def box_0000000 : RayRectangle := box_000000.half true false

private def box_00000000 : RayRectangle := box_0000000.half false false

private def box_000000000 : RayRectangle := box_00000000.half false false

private def box_0000000000 : RayRectangle := box_000000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (14535675/16777216:ℚ) (7966748350083,7966748350098) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16632827/16777216:ℚ) (9863937851370,9863937851374) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (16921605/16777216:ℚ) (10136748864391,10136748864395) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (14278115/16777216:ℚ) (7744170917769,7744170917786) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16375267/16777216:ℚ) (9622943987649,9622943987655) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16654877/16777216:ℚ) (9884671711862,9884671711865) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (14802403/16777216:ℚ) (8199692748943,8199692748957) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0000000000 : Fin 3 → ℚ := ![(9973/524288:ℚ), (2064523/16777216:ℚ), (-1802877/2097152:ℚ)]

private def mixed_0000000000 : ℚ := (115/65536:ℚ)

private def form_0000000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000000 mixed_0000000000

private theorem check_0000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000000) (cross:=mixed_0000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000000) (ps:=profiles) box_0000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw20,pw19] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000000001 : RayRectangle := box_000000000.half true true

private def box_00000000010 : RayRectangle := box_0000000001.half false false

private def box_000000000100 : RayRectangle := box_00000000010.half true false

private def pw21 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (13562549/16777216:ℚ) (7138113047583,7138113047602) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (16708277/16777216:ℚ) (9934950866565,9934950866568) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (16846155/16777216:ℚ) (10065205677834,10065205677838) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw21,![pw22,pw23,pw24,pw22]⟩

private def pw25 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (14406895/16777216:ℚ) (7855168675931,7855168675947) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (16504047/16777216:ℚ) (9743165918459,9743165918464) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (16788241/16777216:ℚ) (10010417443414,10010417443417) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (14669039/16777216:ℚ) (8082910835777,8082910835792) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw25,pw3,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (839613/1048576:ℚ) (7031018108213,7031018108233) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (1036221/1048576:ℚ) (9813894110181,9813894110186) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (1044547/1048576:ℚ) (9939168609497,9939168609500) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (855997/1048576:ℚ) (7249715212836,7249715212855) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw25,pw21,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw35.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw37.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000000100 : Fin 3 → ℚ := ![(1419/65536:ℚ), (1093543/8388608:ℚ), (-223171/262144:ℚ)]

private def mixed_000000000100 : ℚ := (39/8192:ℚ)

private def form_000000000100 : CornerBilinear := cornerBilinearOf 1 shift_000000000100 mixed_000000000100

private theorem check_000000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000000100) (cross:=mixed_000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000000100) (ps:=profiles) box_000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw20,pw18] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_000000000101 : RayRectangle := box_00000000010.half true true

private def box_0000000001010 : RayRectangle := box_000000000101.half false false

private def box_00000000010100 : RayRectangle := box_0000000001010.half true false

private theorem check_00000000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000010100 :=
  adaptiveCornerCheck_omitted (r:=box_00000000010100) (main:=1) ![⟨(9938158176039,9938158176042),
    (10000000000000,10000000000000),
    (9954225439315,9954225439319)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(7031907397361,7031907397381),
    (8905968063341,8905968063362),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000000010101 : RayRectangle := box_0000000001010.half true true

private theorem check_00000000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000010101 :=
  adaptiveCornerCheck_omitted (r:=box_00000000010101) (main:=1) ![⟨(9938158176039,9938158176042),
    (10000000000000,10000000000000),
    (9954225439315,9954225439319)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(6601960017998,6601960018019),
    (8705907122863,8705907122888),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000001010 :=
  adaptiveCornerCheck_split box_0000000001010 true check_00000000010100 check_00000000010101

private def box_0000000001011 : RayRectangle := box_000000000101.half false true

private def pw38 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (26996357/33554432:ℚ) (7084490890113,7084490890132) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33287813/33554432:ℚ) (9874354020117,9874354020121) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (33558907/33554432:ℚ) (10002113873912,10002113873915) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (27258501/33554432:ℚ) (7193834256251,7193834256269) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw38,pw21,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (25054373/33554432:ℚ) (6293925357669,6293925357691) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (33442981/33554432:ℚ) (9947406658621,9947406658624) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (33403739/33554432:ℚ) (9928912868831,9928912868835) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (25316517/33554432:ℚ) (6398619423132,6398619423154) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw38,pw43,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (12462847/16777216:ℚ) (6242767614913,6242767614936) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (16657151/16777216:ℚ) (9886810893268,9886810893271) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (16635137/16777216:ℚ) (9866109216548,9866109216552) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (12724991/16777216:ℚ) (6452166695163,6452166695185) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw25,pw43,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-127/128:ℚ) (-63/64:ℚ) pw35.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-127/128:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw53.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_0000000001011 : Fin 3 → ℚ := ![(3137/131072:ℚ), (570009/4194304:ℚ), (-442767/524288:ℚ)]

private def mixed_0000000001011 : ℚ := (31/4096:ℚ)

private def form_0000000001011 : CornerBilinear := cornerBilinearOf 1 shift_0000000001011 mixed_0000000001011

private theorem check_0000000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000001011) (cross:=mixed_0000000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000001011) (ps:=profiles) box_0000000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt6 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw19,pw20,pw54] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_000000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000101 :=
  adaptiveCornerCheck_split box_000000000101 false check_0000000001010 check_0000000001011

private theorem check_00000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000010 :=
  adaptiveCornerCheck_split box_00000000010 true check_000000000100 check_000000000101

private def box_00000000011 : RayRectangle := box_0000000001.half false true

private def pw55 := cornerPower qLo qHi (6167085/8388608:ℚ) (6140916811124,6140916811147) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (8264237/8388608:ℚ) (9766031733866,9766031733871) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (8250835/8388608:ℚ) (9740941894178,9740941894182) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (6429229/8388608:ℚ) (6559756053133,6559756053154) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw43,![pw55,pw56,pw57,pw58]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw53.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_00000000011 : Fin 3 → ℚ := ![(3013/131072:ℚ), (559725/4194304:ℚ), (-888983/1048576:ℚ)]

private def mixed_00000000011 : ℚ := (103/16384:ℚ)

private def form_00000000011 : CornerBilinear := cornerBilinearOf 1 shift_00000000011 mixed_00000000011

private theorem check_00000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000000011) (cross:=mixed_00000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000000011) (ps:=profiles) box_00000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt9 pt3 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw20,pw59] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000001 :=
  adaptiveCornerCheck_split box_0000000001 false check_00000000010 check_00000000011

private theorem check_000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000 :=
  adaptiveCornerCheck_split box_000000000 true check_0000000000 check_0000000001

private def box_000000001 : RayRectangle := box_00000000.half false true

private def pw60 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw60,pw0,![pw61,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (24153645/33554432:ℚ) (5939082000536,5939082000560) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (32542253/33554432:ℚ) (9526127586752,9526127586758) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (32469459/33554432:ℚ) (9492375624019,9492375624025) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (26250797/33554432:ℚ) (6776903035948,6776903035968) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw60,pw43,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw68.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw53.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000001 : Fin 3 → ℚ := ![(701/32768:ℚ), (135367/1048576:ℚ), (-3580409/4194304:ℚ)]

private def mixed_000000001 : ℚ := (541/131072:ℚ)

private def form_000000001 : CornerBilinear := cornerBilinearOf 1 shift_000000001 mixed_000000001

private theorem check_000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001) (cross:=mixed_000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001) (ps:=profiles) box_000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw20,pw20] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000 :=
  adaptiveCornerCheck_split box_00000000 false check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half false true

private def pw70 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw70,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (11562159/16777216:ℚ) (5542959987876,5542959987901) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (15756463/16777216:ℚ) (9052990831888,9052990831897) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (15700817/16777216:ℚ) (9002369071972,9002369071981) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (13659311/16777216:ℚ) (7218998485321,7218998485340) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw73,pw74,pw75,pw76]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_00000001 : Fin 3 → ℚ := ![(11339/524288:ℚ), (1084781/8388608:ℚ), (-1789747/2097152:ℚ)]

private def mixed_00000001 : ℚ := (1143/262144:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw19,pw77] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_split box_0000000 false check_00000000 check_00000001

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def box_0000001000 : RayRectangle := box_000000100.half false false

private def box_00000010000 : RayRectangle := box_0000001000.half false false

private def box_000000100000 : RayRectangle := box_00000010000.half true false

private def box_0000001000000 : RayRectangle := box_000000100000.half false false

private theorem check_0000001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000000 :=
  adaptiveCornerCheck_omitted (r:=box_0000001000000) (main:=1) ![⟨(9938158176039,9938158176042),
    (10000000000000,10000000000000),
    (9954225439315,9954225439319)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(5976021268554,5976021268578),
    (8502529524126,8502529524154),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001000001 : RayRectangle := box_000000100000.half false true

private def box_00000010000010 : RayRectangle := box_0000001000001.half true false

private def pw78 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (24085101/33554432:ℚ) (5912391032970,5912391032994) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (33522285/33554432:ℚ) (9984819438976,9984819438980) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (33324435/33554432:ℚ) (9891577630101,9891577630105) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (24347245/33554432:ℚ) (6014708988974,6014708988998) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw38,pw78,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (11978231/16777216:ℚ) (5862419018292,5862419018316) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16696823/16777216:ℚ) (9924158339848,9924158339852) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (16595465/16777216:ℚ) (9828842640790,9828842640794) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (12240375/16777216:ℚ) (6067066229144,6067066229168) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw25,pw78,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw87.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_00000010000010 : Fin 3 → ℚ := ![(3353/131072:ℚ), (587187/4194304:ℚ), (-13747/16384:ℚ)]

private def mixed_00000010000010 : ℚ := (5/512:ℚ)

private def form_00000010000010 : CornerBilinear := cornerBilinearOf 1 shift_00000010000010 mixed_00000010000010

private theorem check_00000010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010000010) (cross:=mixed_00000010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010000010) (ps:=profiles) box_00000010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw19,pw19,pw88] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_00000010000011 : RayRectangle := box_0000001000001.half true true

private theorem check_00000010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010000011 :=
  adaptiveCornerCheck_omitted (r:=box_00000010000011) (main:=1) ![⟨(9814899862368,9814899862372),
    (9954225439315,9954225439319),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(5873948022097,5873948022121),
    (8347703019937,8347703019968),
    (8085022628927,8085022628962)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000001 :=
  adaptiveCornerCheck_split box_0000001000001 true check_00000010000010 check_00000010000011

private theorem check_000000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100000 :=
  adaptiveCornerCheck_split box_000000100000 false check_0000001000000 check_0000001000001

private def box_000000100001 : RayRectangle := box_00000010000.half true true

private def box_0000001000010 : RayRectangle := box_000000100001.half true false

private theorem check_0000001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000010 :=
  adaptiveCornerCheck_omitted (r:=box_0000001000010) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(5422711526804,5422711526829),
    (8138039096533,8138039096566),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001000011 : RayRectangle := box_000000100001.half true true

private theorem check_0000001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000011 :=
  adaptiveCornerCheck_omitted (r:=box_0000001000011) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(5032896847427,5032896847453),
    (7924470231221,7924470231258),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100001 :=
  adaptiveCornerCheck_split box_000000100001 true check_0000001000010 check_0000001000011

private theorem check_00000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010000 :=
  adaptiveCornerCheck_split box_00000010000 true check_000000100000 check_000000100001

private def box_00000010001 : RayRectangle := box_0000001000.half false true

private def box_000000100010 : RayRectangle := box_00000010001.half true false

private def pw89 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (11494233/16777216:ℚ) (5491435895966,5491435895991) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (16737113/16777216:ℚ) (9962140739658,9962140739662) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (16555175/16777216:ℚ) (9791048835684,9791048835688) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (11756377/16777216:ℚ) (5691257834025,5691257834050) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw25,pw89,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (2841411/4194304:ℚ) (5394384195901,5394384195926) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (4152131/4194304:ℚ) (9841104089957,9841104089961) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (4105405/4194304:ℚ) (9666153133145,9666153133150) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (2972483/4194304:ℚ) (5794071836286,5794071836310) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw89,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw98.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000100010 : Fin 3 → ℚ := ![(3451/131072:ℚ), (296991/2097152:ℚ), (-219391/262144:ℚ)]

private def mixed_000000100010 : ℚ := (11/1024:ℚ)

private def form_000000100010 : CornerBilinear := cornerBilinearOf 1 shift_000000100010 mixed_000000100010

private theorem check_000000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100010) (cross:=mixed_000000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100010) (ps:=profiles) box_000000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt17 pt10 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw19,pw19,pw88] (by decide +kernel) (gx:=gap6Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_000000100011 : RayRectangle := box_00000010001.half true true

private def box_0000001000110 : RayRectangle := box_000000100011.half false false

private def box_00000010001100 : RayRectangle := box_0000001000110.half true false

private def box_000000100011000 : RayRectangle := box_00000010001100.half false false

private def box_0000001000110000 : RayRectangle := box_000000100011000.half true false

private def pw99 := cornerPower qLo qHi (43/64:ℚ) (5324253436601,5324253436627) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (2813119/4194304:ℚ) (5309500928598,5309500928623) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (4189375/4194304:ℚ) (9981380475660,9981380475663) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (4133697/4194304:ℚ) (9771945408956,9771945408960) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (2878655/4194304:ℚ) (5506881447460,5506881447485) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw25,pw99,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (22924171/33554432:ℚ) (5467112927737,5467112927762) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (33409931/33554432:ℚ) (9931830162180,9931830162184) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33043573/33554432:ℚ) (9759769680582,9759769680587) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (23579531/33554432:ℚ) (5716897426320,5716897426344) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw104,pw89,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (11220335/16777216:ℚ) (5285483812092,5285483812118) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (16725359/16777216:ℚ) (9951054415319,9951054415322) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (16501393/16777216:ℚ) (9740682733156,9740682733161) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (11548015/16777216:ℚ) (5532216665596,5532216665621) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw104,pw99,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-251/256:ℚ) pw114.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-251/256:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-43/64:ℚ) pw115.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-43/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(43/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001000110000 : Fin 3 → ℚ := ![(1813/65536:ℚ), (1216435/8388608:ℚ), (-109047/131072:ℚ)]

private def mixed_0000001000110000 : ℚ := (13/1024:ℚ)

private def form_0000001000110000 : CornerBilinear := cornerBilinearOf 1 shift_0000001000110000 mixed_0000001000110000

private theorem check_0000001000110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001000110000) (cross:=mixed_0000001000110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001000110000) (ps:=profiles) box_0000001000110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw19,pw19,pw87] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0000001000110001 : RayRectangle := box_000000100011000.half true true

private theorem check_0000001000110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000110001 :=
  adaptiveCornerCheck_omitted (r:=box_0000001000110001) (main:=1) ![⟨(9722829208411,9722829208416),
    (9908301040253,9908301040258),
    (9885282125856,9885282125861)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5226462785597,5226462785623),
    (7924470231221,7924470231258),
    (7816141442623,7816141442661)⟩,⟨(5447429961181,5447429961206),
    (8058421710612,8058421710647),
    (7924470231221,7924470231258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000100011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100011000 :=
  adaptiveCornerCheck_split box_000000100011000 true check_0000001000110000 check_0000001000110001

private def box_000000100011001 : RayRectangle := box_00000010001100.half false true

private def pw116 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (10978753/16777216:ℚ) (5106253822008,5106253822034) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (16745921/16777216:ℚ) (9970451394751,9970451394755) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16480831/16777216:ℚ) (9721452046118,9721452046123) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (11306433/16777216:ℚ) (5349910165903,5349910165929) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw104,pw116,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (5714969/8388608:ℚ) (5442829831905,5442829831930) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (8336409/8388608:ℚ) (9901553686685,9901553686688) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (8244199/8388608:ℚ) (9728527479909,9728527479913) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (5911577/8388608:ℚ) (5742579528611,5742579528635) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw121,pw89,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (21893239/33554432:ℚ) (5082586216787,5082586216813) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33427575/33554432:ℚ) (9940144675203,9940144675206) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (32894857/33554432:ℚ) (9690242144177,9690242144182) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (22679671/33554432:ℚ) (5374982443526,5374982443552) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw121,pw116,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-251/256:ℚ) (-125/128:ℚ) pw130.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-251/256:ℚ):ℝ) ((-125/128:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw131 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw131.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000100011001 : Fin 3 → ℚ := ![(1857/65536:ℚ), (19151/131072:ℚ), (-435349/524288:ℚ)]

private def mixed_000000100011001 : ℚ := (7/512:ℚ)

private def form_000000100011001 : CornerBilinear := cornerBilinearOf 1 shift_000000100011001 mixed_000000100011001

private theorem check_000000100011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100011001) (cross:=mixed_000000100011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100011001) (ps:=profiles) box_000000100011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw19,pw19,pw87] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00000010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010001100 :=
  adaptiveCornerCheck_split box_00000010001100 false check_000000100011000 check_000000100011001

private def box_00000010001101 : RayRectangle := box_0000001000110.half true true

private def box_000000100011010 : RayRectangle := box_00000010001101.half false false

private theorem check_000000100011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100011010 :=
  adaptiveCornerCheck_omitted (r:=box_000000100011010) (main:=1) ![⟨(9722829208411,9722829208416),
    (9908301040253,9908301040258),
    (9885282125856,9885282125861)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(5153559756115,5153559756141),
    (7951388489560,7951388489596),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000100011011 : RayRectangle := box_00000010001101.half false true

private def box_0000001000110110 : RayRectangle := box_000000100011011.half true false

private def pw132 := cornerPower qLo qHi (41/64:ℚ) (4937128221282,4937128221309) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (21474687/33554432:ℚ) (4929441710212,4929441710238) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (33533311/33554432:ℚ) (9990025213542,9990025213546) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (32920193/33554432:ℚ) (9702074234650,9702074234655) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (22130047/33554432:ℚ) (5169995957140,5169995957166) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw104,pw132,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (5352609/8388608:ℚ) (4906086197448,4906086197474) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (8367265/8388608:ℚ) (9959704074136,9959704074139) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (8213343/8388608:ℚ) (9670879865726,9670879865731) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (5549217/8388608:ℚ) (5194760085266,5194760085291) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw121,pw132,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-41/64:ℚ) pw141.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-41/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(41/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001000110110 : Fin 3 → ℚ := ![(1941/65536:ℚ), (2493979/16777216:ℚ), (-216659/262144:ℚ)]

private def mixed_0000001000110110 : ℚ := (1/64:ℚ)

private def form_0000001000110110 : CornerBilinear := cornerBilinearOf 1 shift_0000001000110110 mixed_0000001000110110

private theorem check_0000001000110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001000110110) (cross:=mixed_0000001000110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001000110110) (ps:=profiles) box_0000001000110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw19,pw19,pw98] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0000001000110111 : RayRectangle := box_000000100011011.half true true

private theorem check_0000001000110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000110111 :=
  adaptiveCornerCheck_omitted (r:=box_0000001000110111) (main:=1) ![⟨(9661626868712,9661626868718),
    (9885282125856,9885282125861),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4842040359606,4842040359633),
    (7706736735661,7706736735700),
    (7596218781107,7596218781148)⟩,⟨(5105168011401,5105168011427),
    (7870438077136,7870438077173),
    (7734190783907,7734190783946)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000100011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100011011 :=
  adaptiveCornerCheck_split box_000000100011011 true check_0000001000110110 check_0000001000110111

private theorem check_00000010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010001101 :=
  adaptiveCornerCheck_split box_00000010001101 false check_000000100011010 check_000000100011011

private theorem check_0000001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000110 :=
  adaptiveCornerCheck_split box_0000001000110 true check_00000010001100 check_00000010001101

private def box_0000001000111 : RayRectangle := box_000000100011.half false true

private def pw142 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (20927991/33554432:ℚ) (4732027509387,4732027509414) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (33510903/33554432:ℚ) (9979446634436,9979446634439) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (32811529/33554432:ℚ) (9651364980370,9651364980375) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (21714423/33554432:ℚ) (5016947481235,5016947481261) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw121,pw142,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (20799525/33554432:ℚ) (4686071128434,4686071128461) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (33382437/33554432:ℚ) (9918879079674,9918879079677) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (32677851/33554432:ℚ) (9589117311228,9589117311233) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (21848101/33554432:ℚ) (5065987519726,5065987519752) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw7,pw142,![pw147,pw148,pw149,pw150]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-125/128:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-125/128:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw151 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw151.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw151 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001000111 : Fin 3 → ℚ := ![(1913/65536:ℚ), (2480607/16777216:ℚ), (-868059/1048576:ℚ)]

private def mixed_0000001000111 : ℚ := (61/4096:ℚ)

private def form_0000001000111 : CornerBilinear := cornerBilinearOf 1 shift_0000001000111 mixed_0000001000111

private theorem check_0000001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001000111) (cross:=mixed_0000001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001000111) (ps:=profiles) box_0000001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt27 pt18 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw19,pw19,pw87] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_000000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100011 :=
  adaptiveCornerCheck_split box_000000100011 false check_0000001000110 check_0000001000111

private theorem check_00000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010001 :=
  adaptiveCornerCheck_split box_00000010001 true check_000000100010 check_000000100011

private theorem check_0000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000 :=
  adaptiveCornerCheck_split box_0000001000 false check_00000010000 check_00000010001

private def box_0000001001 : RayRectangle := box_000000100.half false true

private def pw152 := cornerPower qLo qHi (20285695/33554432:ℚ) (4503919251411,4503919251438) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (32868607/33554432:ℚ) (9677988830847,9677988830853) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (32143105/33554432:ℚ) (9341601294620,9341601294628) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (22382847/33554432:ℚ) (5263914266378,5263914266403) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw60,pw142,![pw152,pw153,pw154,pw155]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw151.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw151 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001001 : Fin 3 → ℚ := ![(14783/524288:ℚ), (2438011/16777216:ℚ), (-109053/131072:ℚ)]

private def mixed_0000001001 : ℚ := (865/65536:ℚ)

private def form_0000001001 : CornerBilinear := cornerBilinearOf 1 shift_0000001001 mixed_0000001001

private theorem check_0000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001001) (cross:=mixed_0000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001001) (ps:=profiles) box_0000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt28 pt12 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw19,pw19,pw37] (by decide +kernel) (gx:=gap8Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_split box_000000100 false check_0000001000 check_0000001001

private def box_000000101 : RayRectangle := box_00000010.half true true

private def box_0000001010 : RayRectangle := box_000000101.half false false

private def box_00000010100 : RayRectangle := box_0000001010.half true false

private def box_000000101000 : RayRectangle := box_00000010100.half false false

private theorem check_000000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101000 :=
  adaptiveCornerCheck_omitted (r:=box_000000101000) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(4468567003625,4468567003653),
    (7706736735661,7706736735700),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000101001 : RayRectangle := box_00000010100.half false true

private def box_0000001010010 : RayRectangle := box_000000101001.half false false

private def box_00000010100100 : RayRectangle := box_0000001010010.half true false

private theorem check_00000010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100100 :=
  adaptiveCornerCheck_omitted (r:=box_00000010100100) (main:=1) ![⟨(9692210209335,9692210209340),
    (9908301040253,9908301040258),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(4794752799257,4794752799284),
    (7761575861093,7761575861132),
    (7484547983565,7484547983607)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010100101 : RayRectangle := box_0000001010010.half true true

private theorem check_00000010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100101 :=
  adaptiveCornerCheck_omitted (r:=box_00000010100101) (main:=1) ![⟨(9692210209335,9692210209340),
    (9908301040253,9908301040258),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4195786660534,4195786660562),
    (7371682281898,7371682281942),
    (7142184228789,7142184228836)⟩,⟨(4422664096411,4422664096438),
    (7540530056249,7540530056291),
    (7257576926331,7257576926376)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010010 :=
  adaptiveCornerCheck_split box_0000001010010 true check_00000010100100 check_00000010100101

private def box_0000001010011 : RayRectangle := box_000000101001.half false true

private def box_00000010100110 : RayRectangle := box_0000001010011.half true false

private def box_000000101001100 : RayRectangle := box_00000010100110.half false false

private def box_0000001010011000 : RayRectangle := box_000000101001100.half true false

private def pw156 := cornerPower qLo qHi (39/64:ℚ) (4560896427484,4560896427511) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (10222957/16777216:ℚ) (4560430474713,4560430474740) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (16776557/16777216:ℚ) (9999377442425,9999377442428) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (16384659/16777216:ℚ) (9631693210636,9631693210641) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (10616173/16777216:ℚ) (4841564005425,4841564005452) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw121,pw156,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (249/256:ℚ) (9570091093206,9570091093212) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (10431879/16777216:ℚ) (4709028627986,4709028628013) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (16723335/16777216:ℚ) (9949145846694,9949145846697) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (16372345/16777216:ℚ) (9620222564317,9620222564322) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (10890631/16777216:ℚ) (5041445493213,5041445493240) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw161,pw142,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (10190849/16777216:ℚ) (4537749472376,4537749472404) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (16744449/16777216:ℚ) (9969062333431,9969062333434) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16351231/16777216:ℚ) (9600566350394,9600566350400) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (10649601/16777216:ℚ) (4865749038468,4865749038494) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw161,pw156,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (256/249:ℚ) (10115731841170,10115731841176) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-125/128:ℚ) (-249/256:ℚ) pw170.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-125/128:ℚ):ℝ) ((-249/256:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(249/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-39/64:ℚ) pw171.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-39/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(39/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001010011000 : Fin 3 → ℚ := ![(1983/65536:ℚ), (2533877/16777216:ℚ), (-215683/262144:ℚ)]

private def mixed_0000001010011000 : ℚ := (17/1024:ℚ)

private def form_0000001010011000 : CornerBilinear := cornerBilinearOf 1 shift_0000001010011000 mixed_0000001010011000

private theorem check_0000001010011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001010011000) (cross:=mixed_0000001010011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001010011000) (ps:=profiles) box_0000001010011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw19,pw19,pw131] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0000001010011001 : RayRectangle := box_000000101001100.half true true

private theorem check_0000001010011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010011001 :=
  adaptiveCornerCheck_omitted (r:=box_0000001010011001) (main:=1) ![⟨(9600567280999,9600567281005),
    (9862225117251,9862225117256),
    (9839129798638,9839129798644)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4468567003625,4468567003653),
    (7484547983565,7484547983607),
    (7371682281898,7371682281942)⟩,⟨(4771173303652,4771173303679),
    (7679213120492,7679213120532),
    (7540530056249,7540530056291)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000101001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101001100 :=
  adaptiveCornerCheck_split box_000000101001100 true check_0000001010011000 check_0000001010011001

private def box_000000101001101 : RayRectangle := box_00000010100110.half false true

private def pw172 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (4975005/8388608:ℚ) (4368956777251,4368956777278) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (8382877/8388608:ℚ) (9989173883350,9989173883353) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (8164963/8388608:ℚ) (9580747367530,9580747367536) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (5204381/8388608:ℚ) (4692499969968,4692499969995) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw161,pw172,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (9917913/16777216:ℚ) (4346640202700,4346640202727) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (16733657/16777216:ℚ) (9958880581871,9958880581875) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (16296487/16777216:ℚ) (9549671219159,9549671219165) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (10442201/16777216:ℚ) (4716415784245,4716415784272) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw172,![pw177,pw178,pw179,pw180]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-249/256:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-249/256:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw181.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000101001101 : Fin 3 → ℚ := ![(2083/65536:ℚ), (2566417/16777216:ℚ), (-429739/524288:ℚ)]

private def mixed_000000101001101 : ℚ := (39/2048:ℚ)

private def form_000000101001101 : CornerBilinear := cornerBilinearOf 1 shift_000000101001101 mixed_000000101001101

private theorem check_000000101001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101001101) (cross:=mixed_000000101001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101001101) (ps:=profiles) box_000000101001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt28 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw19,pw19,pw131] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_00000010100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100110 :=
  adaptiveCornerCheck_split box_00000010100110 false check_000000101001100 check_000000101001101

private def box_00000010100111 : RayRectangle := box_0000001010011.half true true

private def box_000000101001110 : RayRectangle := box_00000010100111.half false false

private theorem check_000000101001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101001110 :=
  adaptiveCornerCheck_omitted (r:=box_000000101001110) (main:=1) ![⟨(9600567280999,9600567281005),
    (9862225117251,9862225117256),
    (9839129798638,9839129798644)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4195786660534,4195786660562),
    (7371682281898,7371682281942),
    (7142184228789,7142184228836)⟩,⟨(4491583996385,4491583996413),
    (7568410759999,7568410760040),
    (7314787469364,7314787469409)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000101001111 : RayRectangle := box_00000010100111.half false true

private def box_0000001010011110 : RayRectangle := box_000000101001111.half true false

private def box_00000010100111100 : RayRectangle := box_0000001010011110.half false false

private theorem check_00000010100111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100111100 :=
  adaptiveCornerCheck_omitted (r:=box_00000010100111100) (main:=1) ![⟨(9554866413838,9554866413844),
    (9839129798638,9839129798644),
    (9827567705069,9827567705075)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4286008282830,4286008282858),
    (7371682281898,7371682281942),
    (7257576926331,7257576926376)⟩,⟨(4618955502889,4618955502916),
    (7582323815531,7582323815573),
    (7456445280680,7456445280723)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010100111101 : RayRectangle := box_0000001010011110.half false true

private def pw182 := cornerPower qLo qHi (497/512:ℚ) (9539650682460,9539650682466) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (19867923/33554432:ℚ) (4357793217584,4357793217611) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (33499411/33554432:ℚ) (9974022987960,9974022987963) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (32626413/33554432:ℚ) (9565204635562,9565204635568) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (20850963/33554432:ℚ) (4704452268170,4704452268197) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw182,pw172,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (37/64:ℚ) (4195786660534,4195786660562) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (2423331/4194304:ℚ) (4191670874546,4191670874573) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (4192803/4194304:ℚ) (9994328547261,9994328547264) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4072925/4194304:ℚ) (9545225525546,9545225525552) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (2546211/4194304:ℚ) (4533512191137,4533512191164) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw182,pw187,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (9677281/16777216:ℚ) (4180680596209,4180680596237) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16755169/16777216:ℚ) (9979179957395,9979179957398) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (16274975/16777216:ℚ) (9529698993350,9529698993357) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (10201569/16777216:ℚ) (4545317409302,4545317409329) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw7,pw187,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-497/512:ℚ) (-31/32:ℚ) pw16.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-497/512:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-19/32:ℚ) (-37/64:ℚ) pw197.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-19/32:ℚ):ℝ) ((-37/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw197 (B:=(37/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010100111101 : Fin 3 → ℚ := ![(1089/32768:ℚ), (1306113/8388608:ℚ), (-6677/8192:ℚ)]

private def mixed_00000010100111101 : ℚ := (11/512:ℚ)

private def form_00000010100111101 : CornerBilinear := cornerBilinearOf 1 shift_00000010100111101 mixed_00000010100111101

private theorem check_00000010100111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010100111101) (cross:=mixed_00000010100111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010100111101) (ps:=profiles) box_00000010100111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw19,pw19,pw151] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0000001010011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010011110 :=
  adaptiveCornerCheck_split box_0000001010011110 false check_00000010100111100 check_00000010100111101

private def box_0000001010011111 : RayRectangle := box_000000101001111.half true true

private theorem check_0000001010011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010011111 :=
  adaptiveCornerCheck_omitted (r:=box_0000001010011111) (main:=1) ![⟨(9539650682460,9539650682466),
    (9839129798638,9839129798644),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4106275434812,4106275434839),
    (7257576926331,7257576926376),
    (7142184228789,7142184228836)⟩,⟨(4445593683972,4445593683999),
    (7484547983565,7484547983607),
    (7343273971118,7343273971163)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000101001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101001111 :=
  adaptiveCornerCheck_split box_000000101001111 true check_0000001010011110 check_0000001010011111

private theorem check_00000010100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100111 :=
  adaptiveCornerCheck_split box_00000010100111 false check_000000101001110 check_000000101001111

private theorem check_0000001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010011 :=
  adaptiveCornerCheck_split box_0000001010011 true check_00000010100110 check_00000010100111

private theorem check_000000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101001 :=
  adaptiveCornerCheck_split box_000000101001 false check_0000001010010 check_0000001010011

private theorem check_00000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100 :=
  adaptiveCornerCheck_split box_00000010100 false check_000000101000 check_000000101001

private def box_00000010101 : RayRectangle := box_0000001010.half true true

private def box_000000101010 : RayRectangle := box_00000010101.half true false

private theorem check_000000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101010 :=
  adaptiveCornerCheck_omitted (r:=box_000000101010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3842044763828,3842044763856),
    (7142184228789,7142184228836),
    (6907329645557,6907329645606)⟩,⟨(4017478628693,4017478628721),
    (7371682281898,7371682281942),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000101011 : RayRectangle := box_00000010101.half true true

private theorem check_000000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101011 :=
  adaptiveCornerCheck_omitted (r:=box_000000101011) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101 :=
  adaptiveCornerCheck_split box_00000010101 true check_000000101010 check_000000101011

private theorem check_0000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010 :=
  adaptiveCornerCheck_split box_0000001010 true check_00000010100 check_00000010101

private def box_0000001011 : RayRectangle := box_000000101.half false true

private def box_00000010110 : RayRectangle := box_0000001011.half false false

private def box_000000101100 : RayRectangle := box_00000010110.half true false

private def box_0000001011000 : RayRectangle := box_000000101100.half false false

private def box_00000010110000 : RayRectangle := box_0000001011000.half true false

private def pw198 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (10335531/16777216:ℚ) (4640281554464,4640281554491) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (16626987/16777216:ℚ) (9858449126122,9858449126126) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (16272085/16777216:ℚ) (9527017028200,9527017028206) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (10990891/16777216:ℚ) (5115204499321,5115204499347) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw198,pw142,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (19707439/33554432:ℚ) (4302134078801,4302134078829) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (33338927/33554432:ℚ) (9898396388740,9898396388744) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (32459217/33554432:ℚ) (9487630325321,9487630325327) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (21018159/33554432:ℚ) (4764382237626,4764382237652) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw198,pw172,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-123/128:ℚ) pw207.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-123/128:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw207 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010110000 : Fin 3 → ℚ := ![(4129/131072:ℚ), (2561829/16777216:ℚ), (-429987/524288:ℚ)]

private def mixed_00000010110000 : ℚ := (19/1024:ℚ)

private def form_00000010110000 : CornerBilinear := cornerBilinearOf 1 shift_00000010110000 mixed_00000010110000

private theorem check_00000010110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010110000) (cross:=mixed_00000010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010110000) (ps:=profiles) box_00000010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt34 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw19,pw19,pw131] (by decide +kernel) (gx:=gap27Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_00000010110001 : RayRectangle := box_0000001011000.half true true

private def box_000000101100010 : RayRectangle := box_00000010110001.half false false

private def box_0000001011000100 : RayRectangle := box_000000101100010.half true false

private def pw208 := cornerPower qLo qHi (247/256:ℚ) (9448544411521,9448544411527) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (1235727/2097152:ℚ) (4324365835610,4324365835638) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (2087695/2097152:ℚ) (9928621251115,9928621251118) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2032881/2097152:ℚ) (9518632348916,9518632348923) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (1309455/2097152:ℚ) (4740376440192,4740376440219) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw208,pw172,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (19290389/33554432:ℚ) (4158731663193,4158731663221) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (33446165/33554432:ℚ) (9948907756579,9948907756582) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (32483051/33554432:ℚ) (9498674388747,9498674388753) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (20470037/33554432:ℚ) (4568961464752,4568961464779) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw208,pw187,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower (2-qHi) (2-qLo) (256/247:ℚ) (10149646880844,10149646880851) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-247/256:ℚ) pw217.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-247/256:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw217 (B:=(247/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001011000100 : Fin 3 → ℚ := ![(535/16384:ℚ), (1301401/8388608:ℚ), (-26739/32768:ℚ)]

private def mixed_0000001011000100 : ℚ := (21/1024:ℚ)

private def form_0000001011000100 : CornerBilinear := cornerBilinearOf 1 shift_0000001011000100 mixed_0000001011000100

private theorem check_0000001011000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001011000100) (cross:=mixed_0000001011000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001011000100) (ps:=profiles) box_0000001011000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw19,pw19,pw151] (by decide +kernel) (gx:=gap28Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_0000001011000101 : RayRectangle := box_000000101100010.half true true

private def box_00000010110001010 : RayRectangle := box_0000001011000101.half false false

private def box_000000101100010100 : RayRectangle := box_00000010110001010.half true false

private def pw218 := cornerPower qLo qHi (73/128:ℚ) (4106275434812,4106275434839) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (9557041/16777216:ℚ) (4098649648594,4098649648621) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (16766001/16777216:ℚ) (9989407134772,9989407134775) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (16264143/16777216:ℚ) (9519648163099,9519648163105) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (10081329/16777216:ℚ) (4460699359677,4460699359704) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw7,pw218,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (495/512:ℚ) (9478877311630,9478877311636) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (19322475/33554432:ℚ) (4169700628517,4169700628544) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (33478251/33554432:ℚ) (9964039378137,9964039378140) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (32516501/33554432:ℚ) (9514182255685,9514182255691) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (20436587/33554432:ℚ) (4557133600900,4557133600927) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw223,pw187,![pw224,pw225,pw226,pw227]⟩

private def pw228 := cornerPower qLo qHi (19082001/33554432:ℚ) (4087751795637,4087751795665) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (33499921/33554432:ℚ) (9974263659255,9974263659258) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (32494831/33554432:ℚ) (9504134689052,9504134689058) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (20196113/33554432:ℚ) (4472436055793,4472436055820) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw223,pw218,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower (2-qHi) (2-qLo) (512/495:ℚ) (10141131778308,10141131778315) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-495/512:ℚ) pw232.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-495/512:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw232 (B:=(495/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw233 := cornerPower (2-qHi) (2-qLo) (128/73:ℚ) (12624735733528,12624735733607) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-37/64:ℚ) (-73/128:ℚ) pw233.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-37/64:ℚ):ℝ) ((-73/128:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(73/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000101100010100 : Fin 3 → ℚ := ![(1125/32768:ℚ), (1320665/8388608:ℚ), (-1663/2048:ℚ)]

private def mixed_000000101100010100 : ℚ := (3/128:ℚ)

private def form_000000101100010100 : CornerBilinear := cornerBilinearOf 1 shift_000000101100010100 mixed_000000101100010100

private theorem check_000000101100010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101100010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101100010100) (cross:=mixed_000000101100010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101100010100) (ps:=profiles) box_000000101100010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw19,pw19,pw151] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_000000101100010101 : RayRectangle := box_00000010110001010.half true true

private theorem check_000000101100010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101100010101 :=
  adaptiveCornerCheck_omitted (r:=box_000000101100010101) (main:=1) ![⟨(9494057213643,9494057213650),
    (9815995952123,9815995952130),
    (9804414512231,9804414512238)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4061787474817,4061787474845),
    (7200044598027,7200044598073),
    (7142184228789,7142184228836)⟩,⟨(4434123419982,4434123420010),
    (7442365715695,7442365715738),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00000010110001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110001010 :=
  adaptiveCornerCheck_split box_00000010110001010 true check_000000101100010100 check_000000101100010101

private def box_00000010110001011 : RayRectangle := box_0000001011000101.half false true

private def pw234 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (9420815/16777216:ℚ) (4006439574645,4006439574672) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (16760847/16777216:ℚ) (9984540434716,9984540434719) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (16236529/16777216:ℚ) (9494043311928,9494043311935) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (9977871/16777216:ℚ) (4388362298665,4388362298692) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw223,pw234,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (18809555/33554432:ℚ) (3995634956060,3995634956087) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (33489619/33554432:ℚ) (9969402514738,9969402514741) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (32439597/33554432:ℚ) (9478542480190,9478542480196) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (19989203/33554432:ℚ) (4400030539591,4400030539618) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw208,pw234,![pw239,pw240,pw241,pw242]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-495/512:ℚ) (-247/256:ℚ) pw217.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-495/512:ℚ):ℝ) ((-247/256:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw217 (B:=(247/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw243 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-37/64:ℚ) (-9/16:ℚ) pw243.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-37/64:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010110001011 : Fin 3 → ℚ := ![(1089/32768:ℚ), (2627321/16777216:ℚ), (-26657/32768:ℚ)]

private def mixed_00000010110001011 : ℚ := (11/512:ℚ)

private def form_00000010110001011 : CornerBilinear := cornerBilinearOf 1 shift_00000010110001011 mixed_00000010110001011

private theorem check_00000010110001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010110001011) (cross:=mixed_00000010110001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010110001011) (ps:=profiles) box_00000010110001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt41 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw19,pw19,pw151] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_0000001011000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011000101 :=
  adaptiveCornerCheck_split box_0000001011000101 false check_00000010110001010 check_00000010110001011

private theorem check_000000101100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101100010 :=
  adaptiveCornerCheck_split box_000000101100010 true check_0000001011000100 check_0000001011000101

private def box_000000101100011 : RayRectangle := box_00000010110001.half false true

private def pw244 := cornerPower qLo qHi (18745407/33554432:ℚ) (3974058715508,3974058715535) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (33425471/33554432:ℚ) (9939153056829,9939153056832) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (32372673/33554432:ℚ) (9447567945869,9447567945875) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (20056127/33554432:ℚ) (4423402006068,4423402006095) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw198,pw234,![pw244,pw245,pw246,pw247]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-247/256:ℚ) (-123/128:ℚ) pw207.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-247/256:ℚ):ℝ) ((-123/128:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw207 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (-19/32:ℚ) (-9/16:ℚ) pw243.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-19/32:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000101100011 : Fin 3 → ℚ := ![(1099/32768:ℚ), (2624899/16777216:ℚ), (-213337/262144:ℚ)]

private def mixed_000000101100011 : ℚ := (45/2048:ℚ)

private def form_000000101100011 : CornerBilinear := cornerBilinearOf 1 shift_000000101100011 mixed_000000101100011

private theorem check_000000101100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101100011) (cross:=mixed_000000101100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101100011) (ps:=profiles) box_000000101100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt46 pt39 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw19,pw19,pw131] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_00000010110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110001 :=
  adaptiveCornerCheck_split box_00000010110001 false check_000000101100010 check_000000101100011

private theorem check_0000001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011000 :=
  adaptiveCornerCheck_split box_0000001011000 true check_00000010110000 check_00000010110001

private def box_0000001011001 : RayRectangle := box_000000101100.half false true

private def pw248 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (20542603/33554432:ℚ) (4594659557052,4594659557079) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (33125515/33554432:ℚ) (9798157451149,9798157451153) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (32410485/33554432:ℚ) (9465063931796,9465063931802) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (22115467/33554432:ℚ) (5164598357352,5164598357378) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw248,pw142,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (9308557/16777216:ℚ) (3931036743053,3931036743080) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (16648589/16777216:ℚ) (9878757397799,9878757397803) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (16119411/16777216:ℚ) (9385729829050,9385729829057) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (10094989/16777216:ℚ) (4470282920511,4470282920539) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw248,pw234,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (-123/128:ℚ) (-61/64:ℚ) pw257.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-123/128:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw243.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001011001 : Fin 3 → ℚ := ![(4273/131072:ℚ), (2595451/16777216:ℚ), (-856661/1048576:ℚ)]

private def mixed_0000001011001 : ℚ := (83/4096:ℚ)

private def form_0000001011001 : CornerBilinear := cornerBilinearOf 1 shift_0000001011001 mixed_0000001011001

private theorem check_0000001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001011001) (cross:=mixed_0000001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001011001) (ps:=profiles) box_0000001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw19,pw19,pw98] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_000000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101100 :=
  adaptiveCornerCheck_split box_000000101100 false check_0000001011000 check_0000001011001

private def box_000000101101 : RayRectangle := box_00000010110.half true true

private def box_0000001011010 : RayRectangle := box_000000101101.half false false

private def box_00000010110100 : RayRectangle := box_0000001011010.half true false

private def box_000000101101000 : RayRectangle := box_00000010110100.half false false

private def box_0000001011010000 : RayRectangle := box_000000101101000.half true false

private theorem check_0000001011010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011010000 :=
  adaptiveCornerCheck_omitted (r:=box_0000001011010000) (main:=1) ![⟨(9478877311630,9478877311636),
    (9815995952123,9815995952130),
    (9792823357690,9792823357696)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3929400343963,3929400343991),
    (7142184228789,7142184228836),
    (7025453282430,7025453282478)⟩,⟨(4308674223711,4308674223738),
    (7400013128636,7400013128679),
    (7257576926331,7257576926376)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001011010001 : RayRectangle := box_000000101101000.half true true

private theorem check_0000001011010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011010001 :=
  adaptiveCornerCheck_omitted (r:=box_0000001011010001) (main:=1) ![⟨(9478877311630,9478877311636),
    (9815995952123,9815995952130),
    (9792823357690,9792823357696)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3755416155714,3755416155741),
    (7025453282430,7025453282478),
    (6907329645557,6907329645606)⟩,⟨(4128586422880,4128586422908),
    (7286222037983,7286222038028),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000101101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101000 :=
  adaptiveCornerCheck_split box_000000101101000 true check_0000001011010000 check_0000001011010001

private def box_000000101101001 : RayRectangle := box_00000010110100.half false true

private def box_0000001011010010 : RayRectangle := box_000000101101001.half true false

private def pw258 := cornerPower qLo qHi (35/64:ℚ) (3842044763828,3842044763856) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (2291143/4194304:ℚ) (3835099444962,3835099444990) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (4191687/4194304:ℚ) (9990112567295,9990112567299) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (4049465/4194304:ℚ) (9458230598716,9458230598723) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (2438599/4194304:ℚ) (4233605662048,4233605662075) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw208,pw258,![pw259,pw260,pw261,pw262]⟩

private def pw263 := cornerPower qLo qHi (4566255/8388608:ℚ) (3813855791221,3813855791249) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (8367343/8388608:ℚ) (9959851230039,9959851230042) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (8082193/8388608:ℚ) (9427269511397,9427269511403) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (4893935/8388608:ℚ) (4256655724243,4256655724270) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw198,pw258,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-35/64:ℚ) pw267.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-35/64:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw267 (B:=(35/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001011010010 : Fin 3 → ℚ := ![(563/16384:ℚ), (2660827/16777216:ℚ), (-212339/262144:ℚ)]

private def mixed_0000001011010010 : ℚ := (3/128:ℚ)

private def form_0000001011010010 : CornerBilinear := cornerBilinearOf 1 shift_0000001011010010 mixed_0000001011010010

private theorem check_0000001011010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001011010010) (cross:=mixed_0000001011010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001011010010) (ps:=profiles) box_0000001011010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt50 pt47 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw19,pw16,pw151] (by decide +kernel) (gx:=gap33Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_0000001011010011 : RayRectangle := box_000000101101001.half true true

private def box_00000010110100110 : RayRectangle := box_0000001011010011.half false false

private theorem check_00000010110100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110100110 :=
  adaptiveCornerCheck_omitted (r:=box_00000010110100110) (main:=1) ![⟨(9433391420955,9433391420961),
    (9792823357690,9792823357696),
    (9781222460660,9781222460667)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3755416155714,3755416155741),
    (7025453282430,7025453282478),
    (6907329645557,6907329645606)⟩,⟨(4162136486898,4162136486925),
    (7300514666508,7300514666553),
    (7171155817609,7171155817655)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010110100111 : RayRectangle := box_0000001011010011.half false true

private def pw268 := cornerPower qLo qHi (493/512:ℚ) (9418247408409,9418247408416) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (9148541/16777216:ℚ) (3824472174242,3824472174269) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (16750717/16777216:ℚ) (9974977663375,9974977663378) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (16181123/16777216:ℚ) (9442745371743,9442745371750) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (9771133/16777216:ℚ) (4245124919196,4245124919224) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw268,pw258,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (17817121/33554432:ℚ) (3666690175620,3666690175648) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (33545761/33554432:ℚ) (9995904513873,9995904513876) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (32317919/33554432:ℚ) (9422253911755,9422253911762) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (19062305/33554432:ℚ) (4081066409722,4081066409749) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw268,pw273,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (1111567/2097152:ℚ) (3656241973697,3656241973724) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (2094607/2097152:ℚ) (9980772506766,9980772506769) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (2017777/2097152:ℚ) (9406784457512,9406784457519) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (1193487/2097152:ℚ) (4092435259108,4092435259136) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw198,pw273,![pw278,pw279,pw280,pw281]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-493/512:ℚ) (-123/128:ℚ) pw207.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-493/512:ℚ):ℝ) ((-123/128:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw207 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw282 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (-35/64:ℚ) (-17/32:ℚ) pw282.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-35/64:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw282 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010110100111 : Fin 3 → ℚ := ![(1161/32768:ℚ), (673353/4194304:ℚ), (-13213/16384:ℚ)]

private def mixed_00000010110100111 : ℚ := (13/512:ℚ)

private def form_00000010110100111 : CornerBilinear := cornerBilinearOf 1 shift_00000010110100111 mixed_00000010110100111

private theorem check_00000010110100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010110100111) (cross:=mixed_00000010110100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010110100111) (ps:=profiles) box_00000010110100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt51 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw19,pw16,pw181] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_0000001011010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011010011 :=
  adaptiveCornerCheck_split box_0000001011010011 false check_00000010110100110 check_00000010110100111

private theorem check_000000101101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101001 :=
  adaptiveCornerCheck_split box_000000101101001 true check_0000001011010010 check_0000001011010011

private theorem check_00000010110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110100 :=
  adaptiveCornerCheck_split box_00000010110100 false check_000000101101000 check_000000101101001

private def box_00000010110101 : RayRectangle := box_0000001011010.half true true

private theorem check_00000010110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110101 :=
  adaptiveCornerCheck_omitted (r:=box_00000010110101) (main:=1) ![⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(3885631951115,3885631951143),
    (7200044598027,7200044598073),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011010 :=
  adaptiveCornerCheck_split box_0000001011010 true check_00000010110100 check_00000010110101

private def box_0000001011011 : RayRectangle := box_000000101101.half false true

private def box_00000010110110 : RayRectangle := box_0000001011011.half true false

private def pw283 := cornerPower qLo qHi (17656881/33554432:ℚ) (3614560948633,3614560948661) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (33385521/33554432:ℚ) (9920331491088,9920331491092) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (32150479/33554432:ℚ) (9344998210278,9344998210285) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (19229745/33554432:ℚ) (4138028959856,4138028959884) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw248,pw273,![pw283,pw284,pw285,pw286]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw282.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw282 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010110110 : Fin 3 → ℚ := ![(4615/131072:ℚ), (1341191/8388608:ℚ), (-423501/524288:ℚ)]

private def mixed_00000010110110 : ℚ := (51/2048:ℚ)

private def form_00000010110110 : CornerBilinear := cornerBilinearOf 1 shift_00000010110110 mixed_00000010110110

private theorem check_00000010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010110110) (cross:=mixed_00000010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010110110) (ps:=profiles) box_00000010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt54 pt49 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw19,pw16,pw151] (by decide +kernel) (gx:=gap35Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_00000010110111 : RayRectangle := box_0000001011011.half true true

private def box_000000101101110 : RayRectangle := box_00000010110111.half false false

private def box_0000001011011100 : RayRectangle := box_000000101101110.half true false

private def box_00000010110111000 : RayRectangle := box_0000001011011100.half false false

private theorem check_00000010110111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110111000 :=
  adaptiveCornerCheck_omitted (r:=box_00000010110111000) (main:=1) ![⟨(9372869276701,9372869276708),
    (9769611793167,9769611793174),
    (9757991327097,9757991327104)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3584357364111,3584357364138),
    (6907329645557,6907329645606),
    (6787754984220,6787754984271)⟩,⟨(4028539020210,4028539020237),
    (7214458186058,7214458186104),
    (7083989352498,7083989352546)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010110111001 : RayRectangle := box_0000001011011100.half false true

private def pw287 := cornerPower qLo qHi (491/512:ℚ) (9357761214071,9357761214079) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (277391/524288:ℚ) (3645805105044,3645805105072) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (523151/524288:ℚ) (9965649433845,9965649433849) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (503921/524288:ℚ) (9391323925010,9391323925017) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (298895/524288:ℚ) (4103816116776,4103816116804) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw287,pw273,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (33/64:ℚ) (3499936163738,3499936163766) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (17273545/33554432:ℚ) (3490976091121,3490976091149) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (33526473/33554432:ℚ) (9986796627745,9986796627748) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (32206135/33554432:ℚ) (9370651468879,9370651468886) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (18649801/33554432:ℚ) (3941981640809,3941981640836) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw287,pw292,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (245/256:ℚ) (9327572083512,9327572083519) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (1107561/2097152:ℚ) (3635379251727,3635379251755) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (2090601/2097152:ℚ) (9950534826187,9950534826191) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (2013591/2097152:ℚ) (9375872780385,9375872780392) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1197673/2097152:ℚ) (4115208634917,4115208634945) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw297,pw273,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (17241511/33554432:ℚ) (3480720519513,3480720519541) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (33494439/33554432:ℚ) (9971676791087,9971676791091) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (32172633/33554432:ℚ) (9355206439856,9355206439863) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (18683303/33554432:ℚ) (3953211083035,3953211083063) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw297,pw292,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower (2-qHi) (2-qLo) (256/245:ℚ) (10183952754103,10183952754111) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (-491/512:ℚ) (-245/256:ℚ) pw306.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-491/512:ℚ):ℝ) ((-245/256:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw306 (B:=(245/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw307 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (-17/32:ℚ) (-33/64:ℚ) pw307.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-17/32:ℚ):ℝ) ((-33/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw307 (B:=(33/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010110111001 : Fin 3 → ℚ := ![(299/8192:ℚ), (1363051/8388608:ℚ), (-210461/262144:ℚ)]

private def mixed_00000010110111001 : ℚ := (7/256:ℚ)

private def form_00000010110111001 : CornerBilinear := cornerBilinearOf 1 shift_00000010110111001 mixed_00000010110111001

private theorem check_00000010110111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010110111001) (cross:=mixed_00000010110111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010110111001) (ps:=profiles) box_00000010110111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw282,pw19,pw16,pw181] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_0000001011011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011011100 :=
  adaptiveCornerCheck_split box_0000001011011100 false check_00000010110111000 check_00000010110111001

private def box_0000001011011101 : RayRectangle := box_000000101101110.half true true

private theorem check_0000001011011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011011101 :=
  adaptiveCornerCheck_omitted (r:=box_0000001011011101) (main:=1) ![⟨(9357761214071,9357761214079),
    (9769611793167,9769611793174),
    (9746361034200,9746361034208)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3416259908262,3416259908290),
    (6787754984220,6787754984271),
    (6666666666663,6666666666715)⟩,⟨(3863815673398,3863815673425),
    (7113129016652,7113129016699),
    (6966569100456,6966569100505)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000101101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101110 :=
  adaptiveCornerCheck_split box_000000101101110 true check_0000001011011100 check_0000001011011101

private def box_000000101101111 : RayRectangle := box_00000010110111.half false true

private def pw308 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (16762519/33554432:ℚ) (3328706378776,3328706378804) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (33539735/33554432:ℚ) (9993058678651,9993058678654) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (32127337/33554432:ℚ) (9334339118408,9334339118416) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (18204311/33554432:ℚ) (3793783655301,3793783655328) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw297,pw308,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (16698483/33554432:ℚ) (3308574068628,3308574068656) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (33475699/33554432:ℚ) (9962835555092,9962835555095) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (32060301/33554432:ℚ) (9303488012995,9303488013003) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (18271347/33554432:ℚ) (3815949927487,3815949927514) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw248,pw308,![pw313,pw314,pw315,pw316]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (-245/256:ℚ) (-61/64:ℚ) pw257.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-245/256:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw317 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (-17/32:ℚ) (-1/2:ℚ) pw317.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-17/32:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000101101111 : Fin 3 → ℚ := ![(611/16384:ℚ), (2746883/16777216:ℚ), (-209857/262144:ℚ)]

private def mixed_000000101101111 : ℚ := (59/2048:ℚ)

private def form_000000101101111 : CornerBilinear := cornerBilinearOf 1 shift_000000101101111 mixed_000000101101111

private theorem check_000000101101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101101111) (cross:=mixed_000000101101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101101111) (ps:=profiles) box_000000101101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt55 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw282,pw19,pw16,pw181] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_00000010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110111 :=
  adaptiveCornerCheck_split box_00000010110111 false check_000000101101110 check_000000101101111

private theorem check_0000001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011011 :=
  adaptiveCornerCheck_split box_0000001011011 true check_00000010110110 check_00000010110111

private theorem check_000000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101 :=
  adaptiveCornerCheck_split box_000000101101 false check_0000001011010 check_0000001011011

private theorem check_00000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110 :=
  adaptiveCornerCheck_split box_00000010110 true check_000000101100 check_000000101101

private def box_00000010111 : RayRectangle := box_0000001011.half false true

private def pw318 := cornerPower qLo qHi (2055295/4194304:ℚ) (3228503195491,3228503195519) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (4152447/4194304:ℚ) (9842291193277,9842291193281) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (3974017/4194304:ℚ) (9180451423355,9180451423363) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (2317439/4194304:ℚ) (3905097544722,3905097544749) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw60,pw308,![pw318,pw319,pw320,pw321]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw68.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw317.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010111 : Fin 3 → ℚ := ![(9161/262144:ℚ), (333407/2097152:ℚ), (-1699083/2097152:ℚ)]

private def mixed_00000010111 : ℚ := (785/32768:ℚ)

private def form_00000010111 : CornerBilinear := cornerBilinearOf 1 shift_00000010111 mixed_00000010111

private theorem check_00000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010111) (cross:=mixed_00000010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010111) (ps:=profiles) box_00000010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt61 pt29 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw19,pw16,pw98] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_split box_0000001011 false check_00000010110 check_00000010111

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def pw322 := cornerPower qLo qHi (15418213/33554432:ℚ) (2915634235086,2915634235113) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (32195429/33554432:ℚ) (9365714786598,9365714786605) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (30719131/33554432:ℚ) (8694227642875,8694227642886) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (19612517/33554432:ℚ) (4269337618865,4269337618893) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw308,![pw322,pw323,pw324,pw325]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw317.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000011 : Fin 3 → ℚ := ![(34789/1048576:ℚ), (2590201/16777216:ℚ), (-3439281/4194304:ℚ)]

private def mixed_00000011 : ℚ := (1295/65536:ℚ)

private def form_00000011 : CornerBilinear := cornerBilinearOf 1 shift_00000011 mixed_00000011

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011) (cross:=mixed_00000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011) (ps:=profiles) box_00000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt62 pt14 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw19,pw16,pw54] (by decide +kernel) (gx:=gap10Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw326 := cornerPower qLo qHi (28795429/33554432:ℚ) (7847236551960,7847236551976) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (29924827/33554432:ℚ) (8340622184558,8340622184571) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (37184037/33554432:ℚ) (11767924208564,11767924208580) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw43,pw0,![pw326,pw326,pw327,pw328]⟩

private def pw329 := cornerPower qLo qHi (1671483/4194304:ℚ) (2326567446560,2326567446586) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (3768635/4194304:ℚ) (8439904963510,8439904963523) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (3571397/4194304:ℚ) (7750596085954,7750596085970) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (2720059/4194304:ℚ) (5033820767194,5033820767220) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw43,pw308,![pw329,pw330,pw331,pw332]⟩

private def pw333 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw317.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw334 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_000001 : Fin 3 → ℚ := ![(123143/2097152:ℚ), (2881461/16777216:ℚ), (-6600917/8388608:ℚ)]

private def mixed_000001 : ℚ := (18085/262144:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw16,pw16,pw334] (by decide +kernel) (gx:=gap7Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw335 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw308,pw0,![pw335,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (9290653/33554432:ℚ) (1306353235704,1306353235725) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (26067869/33554432:ℚ) (6702206400737,6702206400758) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (24263779/33554432:ℚ) (5982060919427,5982060919450) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw308,pw308,![pw338,pw339,pw340,pw339]⟩

private def pw341 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_00001 : Fin 3 → ℚ := ![(336693/2097152:ℚ), (4162761/16777216:ℚ), (-2677039/4194304:ℚ)]

private def mixed_00001 : ℚ := (560293/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw59,pw59,pw341] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half false false

private def box_000100000 : RayRectangle := box_00010000.half true false

private def box_0001000000 : RayRectangle := box_000100000.half false false

private def box_00010000000 : RayRectangle := box_0001000000.half true false

private theorem check_00010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000 :=
  adaptiveCornerCheck_omitted (r:=box_00010000000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000001 : RayRectangle := box_0001000000.half true true

private theorem check_00010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001 :=
  adaptiveCornerCheck_omitted (r:=box_00010000001) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2546421912146,2546421912172),
    (6419674209098,6419674209153),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_split box_0001000000 true check_00010000000 check_00010000001

private def box_0001000001 : RayRectangle := box_000100000.half false true

private def box_00010000010 : RayRectangle := box_0001000001.half true false

private def box_000100000100 : RayRectangle := box_00010000010.half false false

private def box_0001000001000 : RayRectangle := box_000100000100.half true false

private def box_00010000010000 : RayRectangle := box_0001000001000.half false false

private theorem check_00010000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010000 :=
  adaptiveCornerCheck_omitted (r:=box_00010000010000) (main:=1) ![⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3169748692871,3169748692899),
    (6666666666663,6666666666715),
    (6419674209098,6419674209153)⟩,⟨(3542053937823,3542053937850),
    (6966569100456,6966569100505),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000010001 : RayRectangle := box_0001000001000.half false true

private def box_000100000100010 : RayRectangle := box_00010000010001.half false false

private theorem check_000100000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000100010 :=
  adaptiveCornerCheck_omitted (r:=box_000100000100010) (main:=1) ![⟨(9357761214071,9357761214079),
    (9769611793167,9769611793174),
    (9746361034200,9746361034208)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3169748692871,3169748692899),
    (6666666666663,6666666666715),
    (6419674209098,6419674209153)⟩,⟨(3605578516503,3605578516531),
    (6996055147162,6996055147211),
    (6727404127041,6727404127093)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100000100011 : RayRectangle := box_00010000010001.half false true

private def box_0001000001000110 : RayRectangle := box_000100000100011.half true false

private theorem check_0001000001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001000110 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001000110) (main:=1) ![⟨(9297418971281,9297418971289),
    (9746361034200,9746361034208),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3251161278831,3251161278859),
    (6666666666663,6666666666715),
    (6543997301413,6543997301466)⟩,⟨(3733873101407,3733873101435),
    (7025453282430,7025453282478),
    (6877574383531,6877574383581)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000001000111 : RayRectangle := box_000100000100011.half true true

private theorem check_0001000001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001000111 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001000111) (main:=1) ![⟨(9297418971281,9297418971289),
    (9746361034200,9746361034208),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3089100635975,3089100636003),
    (6543997301413,6543997301466),
    (6419674209098,6419674209153)⟩,⟨(3563182480602,3563182480630),
    (6907329645557,6907329645606),
    (6757627357428,6757627357479)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000100011 :=
  adaptiveCornerCheck_split box_000100000100011 true check_0001000001000110 check_0001000001000111

private theorem check_00010000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010001 :=
  adaptiveCornerCheck_split box_00010000010001 false check_000100000100010 check_000100000100011

private theorem check_0001000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001000 :=
  adaptiveCornerCheck_split box_0001000001000 false check_00010000010000 check_00010000010001

private def box_0001000001001 : RayRectangle := box_000100000100.half true true

private theorem check_0001000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001001 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001001) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2851796025968,2851796025995),
    (6419674209098,6419674209153),
    (6165745954114,6165745954171)⟩,⟨(3251161278831,3251161278859),
    (6787754984220,6787754984271),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000100 :=
  adaptiveCornerCheck_split box_000100000100 true check_0001000001000 check_0001000001001

private def box_000100000101 : RayRectangle := box_00010000010.half false true

private def box_0001000001010 : RayRectangle := box_000100000101.half false false

private def box_00010000010100 : RayRectangle := box_0001000001010.half true false

private def box_000100000101000 : RayRectangle := box_00010000010100.half false false

private def box_0001000001010000 : RayRectangle := box_000100000101000.half true false

private def pw342 := cornerPower qLo qHi (31/64:ℚ) (3169748692871,3169748692899) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (16220015/33554432:ℚ) (3159581002677,3159581002705) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (33521519/33554432:ℚ) (9984457819794,9984457819797) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (32014481/33554432:ℚ) (9282422566412,9282422566420) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (17792879/33554432:ℚ) (3658786097403,3658786097430) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw248,pw342,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (243/256:ℚ) (9207176050528,9207176050536) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (16634449/33554432:ℚ) (3288487496156,3288487496184) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (33411665/33554432:ℚ) (9932647174082,9932647174085) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (31993263/33554432:ℚ) (9272673700344,9272673700352) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (18338385/33554432:ℚ) (3838164487035,3838164487063) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw347,pw308,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (8078007/16777216:ℚ) (3139843953549,3139843953576) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (16728759/16777216:ℚ) (9954260812969,9954260812972) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (15973705/16777216:ℚ) (9251618903102,9251618903110) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (8929975/16777216:ℚ) (3680669904280,3680669904308) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw347,pw342,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower (2-qHi) (2-qLo) (256/243:ℚ) (10218657210917,10218657210925) (by decide +kernel)

private def gap49Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-243/256:ℚ) pw356.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-243/256:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw356 (B:=(243/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw357 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def gap50Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-31/64:ℚ) pw357.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-31/64:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw357 (B:=(31/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000001010000 : Fin 3 → ℚ := ![(1279/32768:ℚ), (2798091/16777216:ℚ), (-13017/16384:ℚ)]

private def mixed_0001000001010000 : ℚ := (33/1024:ℚ)

private def form_0001000001010000 : CornerBilinear := cornerBilinearOf 1 shift_0001000001010000 mixed_0001000001010000

private theorem check_0001000001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000001010000) (cross:=mixed_0001000001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000001010000) (ps:=profiles) box_0001000001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt68 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw317,pw19,pw16,pw243] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_0001000001010001 : RayRectangle := box_000100000101000.half true true

private theorem check_0001000001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001010001) (main:=1) ![⟨(9237220924104,9237220924112),
    (9723070854223,9723070854231),
    (9699741024425,9699741024433)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3089100635975,3089100636003),
    (6543997301413,6543997301466),
    (6419674209098,6419674209153)⟩,⟨(3605578516503,3605578516531),
    (6936994239503,6936994239552),
    (6787754984220,6787754984271)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000101000 :=
  adaptiveCornerCheck_split box_000100000101000 true check_0001000001010000 check_0001000001010001

private def box_000100000101001 : RayRectangle := box_00010000010100.half false true

private def pw358 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (3919523/8388608:ℚ) (2993908679453,2993908679480) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (8375971/8388608:ℚ) (9976133889824,9976133889827) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (7975261/8388608:ℚ) (9230346513703,9230346513711) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (4345507/8388608:ℚ) (3525789167028,3525789167056) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw347,pw358,![pw359,pw360,pw361,pw362]⟩

private def pw363 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (16570417/33554432:ℚ) (3268446729119,3268446729146) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (33347633/33554432:ℚ) (9902493559319,9902493559323) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (31926223/33554432:ℚ) (9241896216612,9241896216620) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (18405425/33554432:ℚ) (3860427265867,3860427265895) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw363,pw308,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (15614129/33554432:ℚ) (2974572336958,2974572336985) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (33439921/33554432:ℚ) (9945964099285,9945964099288) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (31833935/33554432:ℚ) (9199589405934,9199589405942) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (17449137/33554432:ℚ) (3547388758076,3547388758104) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw363,pw358,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower (2-qHi) (2-qLo) (128/121:ℚ) (10236161389717,10236161389726) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (-243/256:ℚ) (-121/128:ℚ) pw372.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-243/256:ℚ):ℝ) ((-121/128:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw372 (B:=(121/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw373 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def gap52Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw373.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw373 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100000101001 : Fin 3 → ℚ := ![(163/4096:ℚ), (2818449/16777216:ℚ), (-207651/262144:ℚ)]

private def mixed_000100000101001 : ℚ := (69/2048:ℚ)

private def form_000100000101001 : CornerBilinear := cornerBilinearOf 1 shift_000100000101001 mixed_000100000101001

private theorem check_000100000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000101001) (cross:=mixed_000100000101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000101001) (ps:=profiles) box_000100000101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw317,pw19,pw16,pw243] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_00010000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010100 :=
  adaptiveCornerCheck_split box_00010000010100 false check_000100000101000 check_000100000101001

private def box_00010000010101 : RayRectangle := box_0001000001010.half true true

private theorem check_00010000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010101 :=
  adaptiveCornerCheck_omitted (r:=box_00010000010101) (main:=1) ![⟨(9207176050528,9207176050536),
    (9723070854223,9723070854231),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2851796025968,2851796025995),
    (6419674209098,6419674209153),
    (6165745954114,6165745954171)⟩,⟨(3374702610724,3374702610752),
    (6847727501586,6847727501636),
    (6543997301413,6543997301466)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001010 :=
  adaptiveCornerCheck_split box_0001000001010 true check_00010000010100 check_00010000010101

private def box_0001000001011 : RayRectangle := box_000100000101.half false true

private def box_00010000010110 : RayRectangle := box_0001000001011.half true false

private def pw374 := cornerPower qLo qHi (15486209/33554432:ℚ) (2936040374065,2936040374092) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (33312001/33554432:ℚ) (9885728581587,9885728581590) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (31699711/33554432:ℚ) (9138186197178,9138186197186) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (17583361/33554432:ℚ) (3590735750340,3590735750368) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw60,pw358,![pw374,pw375,pw376,pw377]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (-121/128:ℚ) (-15/16:ℚ) pw68.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((-121/128:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000010110 : Fin 3 → ℚ := ![(5207/131072:ℚ), (176085/1048576:ℚ), (-415423/524288:ℚ)]

private def mixed_00010000010110 : ℚ := (137/4096:ℚ)

private def form_00010000010110 : CornerBilinear := cornerBilinearOf 1 shift_00010000010110 mixed_00010000010110

private theorem check_00010000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000010110) (cross:=mixed_00010000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000010110) (ps:=profiles) box_00010000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt62 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw317,pw19,pw16,pw243] (by decide +kernel) (gx:=gap53Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_00010000010111 : RayRectangle := box_0001000001011.half true true

private def pw378 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (14659991/33554432:ℚ) (2691670083011,2691670083037) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (33534359/33554432:ℚ) (9990520064473,9990520064476) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (31739497/33554432:ℚ) (9156371198554,9156371198562) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (16494999/33554432:ℚ) (3244900406082,3244900406109) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw363,pw378,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (7266115/16777216:ℚ) (2654585306679,2654585306706) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (16703299/16777216:ℚ) (9930259816231,9930259816235) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (15802557/16777216:ℚ) (9095002315630,9095002315638) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (8314691/16777216:ℚ) (3286899976998,3286899977025) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw60,pw378,![pw383,pw384,pw385,pw386]⟩

private def pw387 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap54Cap : ℚ := cornerBlendUpper qHi (-15/32:ℚ) (-7/16:ℚ) pw387.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-15/32:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw387 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000010111 : Fin 3 → ℚ := ![(5537/131072:ℚ), (722385/4194304:ℚ), (-410611/524288:ℚ)]

private def mixed_00010000010111 : ℚ := (159/4096:ℚ)

private def form_00010000010111 : CornerBilinear := cornerBilinearOf 1 shift_00010000010111 mixed_00010000010111

private theorem check_00010000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000010111) (cross:=mixed_00010000010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000010111) (ps:=profiles) box_00010000010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt74 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw373,pw19,pw16,pw282] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private theorem check_0001000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001011 :=
  adaptiveCornerCheck_split box_0001000001011 true check_00010000010110 check_00010000010111

private theorem check_000100000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000101 :=
  adaptiveCornerCheck_split box_000100000101 false check_0001000001010 check_0001000001011

private theorem check_00010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010 :=
  adaptiveCornerCheck_split box_00010000010 false check_000100000100 check_000100000101

private def box_00010000011 : RayRectangle := box_0001000001.half true true

private def box_000100000110 : RayRectangle := box_00010000011.half false false

private theorem check_000100000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000110 :=
  adaptiveCornerCheck_omitted (r:=box_000100000110) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2774259099357,2774259099384),
    (6543997301413,6543997301466),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100000111 : RayRectangle := box_00010000011.half false true

private def box_0001000001110 : RayRectangle := box_000100000111.half true false

private theorem check_0001000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001110 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001110) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2546421912146,2546421912172),
    (6165745954114,6165745954171),
    (5904169184603,5904169184663)⟩,⟨(3089100635975,3089100636003),
    (6666666666663,6666666666715),
    (6293618815931,6293618815987)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000001111 : RayRectangle := box_000100000111.half true true

private theorem check_0001000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001111 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001111) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(2774259099357,2774259099384),
    (6419674209098,6419674209153),
    (6035963051015,6035963051073)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000111 :=
  adaptiveCornerCheck_split box_000100000111 true check_0001000001110 check_0001000001111

private theorem check_00010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011 :=
  adaptiveCornerCheck_split box_00010000011 false check_000100000110 check_000100000111

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_split box_0001000001 true check_00010000010 check_00010000011

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 false check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half true true

private def box_0001000010 : RayRectangle := box_000100001.half true false

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(2112786109142,2112786109167),
    (6165745954114,6165745954171),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000011 : RayRectangle := box_000100001.half true true

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_omitted (r:=box_0001000011) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 true check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 true check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half false true

private def box_000100010 : RayRectangle := box_00010001.half true false

private def box_0001000100 : RayRectangle := box_000100010.half false false

private def box_00010001000 : RayRectangle := box_0001000100.half true false

private def pw388 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (15930215/33554432:ℚ) (3070575984543,3070575984570) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (32707431/33554432:ℚ) (9602878541316,9602878541322) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (31255705/33554432:ℚ) (8936151373234,8936151373244) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (19075943/33554432:ℚ) (4085695107068,4085695107096) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw388,pw308,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (219083/524288:ℚ) (2508191247504,2508191247530) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (513995/524288:ℚ) (9690626407233,9690626407238) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (485429/524288:ℚ) (8850997083743,8850997083753) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (268235/524288:ℚ) (3456921959331,3456921959358) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw388,pw378,![pw393,pw394,pw395,pw396]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw59.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw387.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw387 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001000 : Fin 3 → ℚ := ![(21959/524288:ℚ), (1434333/8388608:ℚ), (-103093/131072:ℚ)]

private def mixed_00010001000 : ℚ := (1227/32768:ℚ)

private def form_00010001000 : CornerBilinear := cornerBilinearOf 1 shift_00010001000 mixed_00010001000

private theorem check_00010001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001000) (cross:=mixed_00010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001000) (ps:=profiles) box_00010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw317,pw19,pw16,pw181] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_00010001001 : RayRectangle := box_0001000100.half true true

private def box_000100010010 : RayRectangle := box_00010001001.half false false

private def box_0001000100100 : RayRectangle := box_000100010010.half false false

private def box_00010001001000 : RayRectangle := box_0001000100100.half true false

private def pw397 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (6790305/16777216:ℚ) (2384395028472,2384395028498) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (16751777/16777216:ℚ) (9975978150318,9975978150321) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (15754079/16777216:ℚ) (9050819934133,9050819934142) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (7838881/16777216:ℚ) (2993808800128,2993808800155) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw60,pw397,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower qLo qHi (119/128:ℚ) (8908720203670,8908720203680) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (14404481/33554432:ℚ) (2617694216034,2617694216061) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (33278849/33554432:ℚ) (9870139869422,9870139869426) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (31470719/33554432:ℚ) (9033780421928,9033780421937) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (16763777/33554432:ℚ) (3329102333356,3329102333383) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw402,pw378,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (13453047/33554432:ℚ) (2348994779700,2348994779725) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (33375991/33554432:ℚ) (9915843586074,9915843586077) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (31373577/33554432:ℚ) (8989623736601,8989623736610) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (15812343/33554432:ℚ) (3034643603808,3034643603835) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw402,pw397,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower (2-qHi) (2-qLo) (128/119:ℚ) (10307215014260,10307215014271) (by decide +kernel)

private def gap57Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-119/128:ℚ) pw411.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-119/128:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw411 (B:=(119/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw412 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def gap58Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw412.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw412 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001001000 : Fin 3 → ℚ := ![(5927/131072:ℚ), (1484683/8388608:ℚ), (-101253/131072:ℚ)]

private def mixed_00010001001000 : ℚ := (93/2048:ℚ)

private def form_00010001001000 : CornerBilinear := cornerBilinearOf 1 shift_00010001001000 mixed_00010001001000

private theorem check_00010001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001001000) (cross:=mixed_00010001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001001000) (ps:=profiles) box_00010001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt79 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw387,pw19,pw16,pw317] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_00010001001001 : RayRectangle := box_0001000100100.half true true

private theorem check_00010001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001001001 :=
  adaptiveCornerCheck_omitted (r:=box_00010001001001) (main:=1) ![⟨(8968120748267,8968120748277),
    (9629511313651,9629511313660),
    (9582488958570,9582488958580)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(2890859585170,2890859585197),
    (6482047236146,6482047236200),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000100100 :=
  adaptiveCornerCheck_split box_0001000100100 true check_00010001001000 check_00010001001001

private def box_0001000100101 : RayRectangle := box_000100010010.half false true

private def pw413 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (12504217/33554432:ℚ) (2091881373951,2091881373976) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (33475737/33554432:ℚ) (9962853479963,9962853479966) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (31273831/33554432:ℚ) (8944366529647,8944366529657) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (14863513/33554432:ℚ) (2751136940241,2751136940268) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw402,pw413,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (14276745/33554432:ℚ) (2580997742193,2580997742220) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (33151113/33554432:ℚ) (9810160869365,9810160869369) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (31336311/33554432:ℚ) (8972705374412,8972705374421) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (16898185/33554432:ℚ) (3371507180755,3371507180783) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw418,pw378,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (6188443/16777216:ℚ) (2058219642779,2058219642804) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (16674203/16777216:ℚ) (9902857374641,9902857374645) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (15569509/16777216:ℚ) (8883332642135,8883332642145) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (7499163/16777216:ℚ) (2790791273265,2790791273292) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw418,pw413,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (-119/128:ℚ) (-59/64:ℚ) pw427.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-119/128:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw427 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw428 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap60Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw428.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw428 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000100101 : Fin 3 → ℚ := ![(6171/131072:ℚ), (1508315/8388608:ℚ), (-803493/1048576:ℚ)]

private def mixed_0001000100101 : ℚ := (405/8192:ℚ)

private def form_0001000100101 : CornerBilinear := cornerBilinearOf 1 shift_0001000100101 mixed_0001000100101

private theorem check_0001000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000100101) (cross:=mixed_0001000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000100101) (ps:=profiles) box_0001000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt82 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw387,pw19,pw16,pw282] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private theorem check_000100010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010010 :=
  adaptiveCornerCheck_split box_000100010010 false check_0001000100100 check_0001000100101

private def box_000100010011 : RayRectangle := box_00010001001.half false true

private def pw429 := cornerPower qLo qHi (6061141/16777216:ℚ) (1991518061068,1991518061093) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (16546901/16777216:ℚ) (9783294109710,9783294109714) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (15434667/16777216:ℚ) (8761702178387,8761702178398) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (7634005/16777216:ℚ) (2870743604517,2870743604544) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw388,pw413,![pw429,pw430,pw431,pw432]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw59.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100010011 : Fin 3 → ℚ := ![(6257/131072:ℚ), (1513389/8388608:ℚ), (-200593/262144:ℚ)]

private def mixed_000100010011 : ℚ := (829/16384:ℚ)

private def form_000100010011 : CornerBilinear := cornerBilinearOf 1 shift_000100010011 mixed_000100010011

private theorem check_000100010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100010011) (cross:=mixed_000100010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100010011) (ps:=profiles) box_000100010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt78 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw387,pw19,pw68,pw282] (by decide +kernel) (gx:=gap61Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private theorem check_00010001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001001 :=
  adaptiveCornerCheck_split box_00010001001 false check_000100010010 check_000100010011

private theorem check_0001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000100 :=
  adaptiveCornerCheck_split box_0001000100 true check_00010001000 check_00010001001

private def box_0001000101 : RayRectangle := box_000100010.half false true

private def pw433 := cornerPower qLo qHi (2903329/8388608:ℚ) (1860627120983,1860627121007) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (8146209/8388608:ℚ) (9545892284449,9545892284455) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (7582431/8388608:ℚ) (8520195768668,8520195768680) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (3951905/8388608:ℚ) (3033207087831,3033207087858) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw3,pw413,![pw433,pw434,pw435,pw436]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw428.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw428 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000101 : Fin 3 → ℚ := ![(12215/262144:ℚ), (2979817/16777216:ℚ), (-1622737/2097152:ℚ)]

private def mixed_0001000101 : ℚ := (759/16384:ℚ)

private def form_0001000101 : CornerBilinear := cornerBilinearOf 1 shift_0001000101 mixed_0001000101

private theorem check_0001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000101) (cross:=mixed_0001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000101) (ps:=profiles) box_0001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt85 pt63 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw317,pw19,pw68,pw181] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_split box_000100010 false check_0001000100 check_0001000101

private def box_000100011 : RayRectangle := box_00010001.half true true

private def box_0001000110 : RayRectangle := box_000100011.half false false

private def box_00010001100 : RayRectangle := box_0001000110.half true false

private def box_000100011000 : RayRectangle := box_00010001100.half false false

private theorem check_000100011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011000 :=
  adaptiveCornerCheck_omitted (r:=box_000100011000) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(2472087343773,2472087343799),
    (6293618815931,6293618815987),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100011001 : RayRectangle := box_00010001100.half false true

private def box_0001000110010 : RayRectangle := box_000100011001.half true false

private def pw437 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (11431173/33554432:ℚ) (1814587323545,1814587323569) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (33451269/33554432:ℚ) (9951314213640,9951314213643) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (31036155/33554432:ℚ) (8836867294137,8836867294147) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (14052613/33554432:ℚ) (2517071648633,2517071648659) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw418,pw437,![pw438,pw439,pw440,pw441]⟩

private def pw442 := cornerPower qLo qHi (5588543/16777216:ℚ) (1751076597766,1751076597790) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (16598591/16777216:ℚ) (9831777213313,9831777213318) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (15382977/16777216:ℚ) (8715240922367,8715240922378) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (7161407/16777216:ℚ) (2594210567953,2594210567980) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw388,pw437,![pw442,pw443,pw444,pw445]⟩

private def pw446 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def gap64Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw446.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw446 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000110010 : Fin 3 → ℚ := ![(859/16384:ℚ), (1574973/8388608:ℚ), (-195461/262144:ℚ)]

private def mixed_0001000110010 : ℚ := (517/8192:ℚ)

private def form_0001000110010 : CornerBilinear := cornerBilinearOf 1 shift_0001000110010 mixed_0001000110010

private theorem check_0001000110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000110010) (cross:=mixed_0001000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000110010) (ps:=profiles) box_0001000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt87 pt85 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw428,pw19,pw68,pw373] (by decide +kernel) (gx:=gap61Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_0001000110011 : RayRectangle := box_000100011001.half true true

private theorem check_0001000110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110011 :=
  adaptiveCornerCheck_omitted (r:=box_0001000110011) (main:=1) ![⟨(8672578755516,8672578755527),
    (9535302314482,9535302314493),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(2472087343773,2472087343799),
    (6165745954114,6165745954171),
    (5770253977045,5770253977105)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011001 :=
  adaptiveCornerCheck_split box_000100011001 true check_0001000110010 check_0001000110011

private theorem check_00010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100 :=
  adaptiveCornerCheck_split box_00010001100 false check_000100011000 check_000100011001

private def box_00010001101 : RayRectangle := box_0001000110.half true true

private theorem check_00010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001101 :=
  adaptiveCornerCheck_omitted (r:=box_00010001101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_split box_0001000110 true check_00010001100 check_00010001101

private def box_0001000111 : RayRectangle := box_000100011.half false true

private def box_00010001110 : RayRectangle := box_0001000111.half true false

private def pw447 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (5117595/16777216:ℚ) (1523027602525,1523027602547) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (16651931/16777216:ℚ) (9881900625347,9881900625351) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (15329637/16777216:ℚ) (8667392224260,8667392224272) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (6690459/16777216:ℚ) (2329064737651,2329064737676) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw388,pw447,![pw448,pw449,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (2432147/8388608:ℚ) (1405288643630,1405288643651) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (8199315/8388608:ℚ) (9644713481007,9644713481012) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (7529325/8388608:ℚ) (8425808750882,8425808750894) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (3480723/8388608:ℚ) (2480344085183,2480344085209) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw3,pw447,![pw452,pw453,pw454,pw455]⟩

private def pw456 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw456.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw456 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001110 : Fin 3 → ℚ := ![(14753/262144:ℚ), (807067/4194304:ℚ), (-96245/131072:ℚ)]

private def mixed_00010001110 : ℚ := (591/8192:ℚ)

private def form_00010001110 : CornerBilinear := cornerBilinearOf 1 shift_00010001110 mixed_00010001110

private theorem check_00010001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001110) (cross:=mixed_00010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001110) (ps:=profiles) box_00010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt89 pt86 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw428,pw19,pw68,pw317] (by decide +kernel) (gx:=gap62Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_00010001111 : RayRectangle := box_0001000111.half true true

private def box_000100011110 : RayRectangle := box_00010001111.half false false

private theorem check_000100011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011110 :=
  adaptiveCornerCheck_omitted (r:=box_000100011110) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(2182974299254,2182974299279),
    (6035963051015,6035963051073),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100011111 : RayRectangle := box_00010001111.half false true

private def pw457 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (4990913/16777216:ℚ) (1463706525252,1463706525274) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (16525249/16777216:ℚ) (9763011717498,9763011717502) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (15194175/16777216:ℚ) (8546313518965,8546313518977) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (6825921/16777216:ℚ) (2404247670836,2404247670862) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw457,pw447,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (4055617/16777216:ℚ) (1053446127650,1053446127669) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (16638529/16777216:ℚ) (9869297965076,9869297965080) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (15080895/16777216:ℚ) (8445544995628,8445544995640) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (5890625/16777216:ℚ) (1903451396629,1903451396653) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw457,pw333,![pw462,pw463,pw464,pw465]⟩

private def pw466 := cornerPower qLo qHi (1964921/8388608:ℚ) (1002137052507,1002137052525) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (8256377/8388608:ℚ) (9751314165465,9751314165469) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (7472263/8388608:ℚ) (8324823769214,8324823769227) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (3013497/8388608:ℚ) (1973764534207,1973764534232) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw3,pw333,![pw466,pw467,pw468,pw469]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw470 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap67Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw470.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw470 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100011111 : Fin 3 → ℚ := ![(8673/131072:ℚ), (863149/4194304:ℚ), (-90725/131072:ℚ)]

private def mixed_000100011111 : ℚ := (211/2048:ℚ)

private def form_000100011111 : CornerBilinear := cornerBilinearOf 1 shift_000100011111 mixed_000100011111

private theorem check_000100011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100011111) (cross:=mixed_000100011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100011111) (ps:=profiles) box_000100011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt92 pt90 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw456,pw19,pw59,pw387] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_00010001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111 :=
  adaptiveCornerCheck_split box_00010001111 false check_000100011110 check_000100011111

private theorem check_0001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111 :=
  adaptiveCornerCheck_split box_0001000111 true check_00010001110 check_00010001111

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 false check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 true check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 false check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw471 := cornerPower qLo qHi (5855837/33554432:ℚ) (628555143638,628555143653) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (31021661/33554432:ℚ) (8830327285206,8830327285216) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (27698595/33554432:ℚ) (7378788520561,7378788520579) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (14244445/33554432:ℚ) (2571748793478,2571748793505) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw43,pw333,![pw471,pw472,pw473,pw474]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw470.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw470 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001001 : Fin 3 → ℚ := ![(135807/2097152:ℚ), (837239/4194304:ℚ), (-3066711/4194304:ℚ)]

private def mixed_0001001 : ℚ := (21251/262144:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt93 pt65 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw373,pw19,pw68,pw131] (by decide +kernel) (gx:=gap7Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half true false

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010001 : RayRectangle := box_000101000.half true true

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0001010001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half true false

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_omitted (r:=box_0001010010) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010011 : RayRectangle := box_000101001.half true true

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_omitted (r:=box_0001010011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 true check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def box_000101010 : RayRectangle := box_00010101.half false false

private def box_0001010100 : RayRectangle := box_000101010.half false false

private def box_00010101000 : RayRectangle := box_0001010100.half true false

private theorem check_00010101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101000 :=
  adaptiveCornerCheck_omitted (r:=box_00010101000) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010101001 : RayRectangle := box_0001010100.half true true

private theorem check_00010101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101001 :=
  adaptiveCornerCheck_omitted (r:=box_00010101001) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100 :=
  adaptiveCornerCheck_split box_0001010100 true check_00010101000 check_00010101001

private def box_0001010101 : RayRectangle := box_000101010.half false true

private def pw475 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (1839303/8388608:ℚ) (902509265032,902509265049) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (8130759/8388608:ℚ) (9517213059119,9517213059125) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (7335737/8388608:ℚ) (8085037530563,8085037530577) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (3150023/8388608:ℚ) (2117360043075,2117360043100) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw475,pw333,![pw476,pw477,pw478,pw479]⟩

private def pw480 := cornerPower qLo qHi (926211/8388608:ℚ) (304244432994,304244433004) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (8266243/8388608:ℚ) (9769789209029,9769789209034) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (7200253/8388608:ℚ) (7849648147306,7849648147322) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (2236931/8388608:ℚ) (1230757203223,1230757203244) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw475,pw69,![pw480,pw481,pw482,pw483]⟩

private def pw484 := cornerPower qLo qHi (3427833/16777216:ℚ) (806958094098,806958094115) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (16010745/16777216:ℚ) (9285643766695,9285643766703) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (14397959/16777216:ℚ) (7847447766202,7847447766218) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (6573561/16777216:ℚ) (2264896337249,2264896337274) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw21,pw333,![pw484,pw485,pw486,pw487]⟩

private def pw488 := cornerPower qLo qHi (1609735/16777216:ℚ) (243535816365,243535816375) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (16289799/16777216:ℚ) (9543460276133,9543460276139) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (14118905/16777216:ℚ) (7607752664105,7607752664122) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (4755463/16777216:ℚ) (1355782724786,1355782724808) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw21,pw69,![pw488,pw489,pw490,pw491]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw37.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw492 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw492.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw492 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010101 : Fin 3 → ℚ := ![(27543/262144:ℚ), (2080619/8388608:ℚ), (-279643/524288:ℚ)]

private def mixed_0001010101 : ℚ := (4043/16384:ℚ)

private def form_0001010101 : CornerBilinear := cornerBilinearOf 1 shift_0001010101 mixed_0001010101

private theorem check_0001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010101) (cross:=mixed_0001010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010101) (ps:=profiles) box_0001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt96 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw470,pw19,pw18,pw412] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_split box_000101010 false check_0001010100 check_0001010101

private def box_000101011 : RayRectangle := box_00010101.half false true

private def pw493 := cornerPower qLo qHi (1130315/16777216:ℚ) (139054193115,139054193122) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (15810379/16777216:ℚ) (9102138648791,9102138648800) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (13549749/16777216:ℚ) (7127438458911,7127438458930) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (5324619/16777216:ℚ) (1621828723501,1621828723524) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw43,pw69,![pw493,pw494,pw495,pw496]⟩

private def pw497 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_000101011 : Fin 3 → ℚ := ![(130725/1048576:ℚ), (4428427/16777216:ℚ), (-1006187/2097152:ℚ)]

private def mixed_000101011 : ℚ := (40989/131072:ℚ)

private def form_000101011 : CornerBilinear := cornerBilinearOf 1 shift_000101011 mixed_000101011

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101011) (cross:=mixed_000101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101011) (ps:=profiles) box_000101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt98 pt94 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw497,pw19,pw18,pw387] (by decide +kernel) (gx:=gap5Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 false check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def box_0001011000 : RayRectangle := box_000101100.half false false

private theorem check_0001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011000 :=
  adaptiveCornerCheck_omitted (r:=box_0001011000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011001 : RayRectangle := box_000101100.half false true

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_omitted (r:=box_0001011001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_split box_000101100 false check_0001011000 check_0001011001

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half true false

private theorem check_00010110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_omitted (r:=box_00010110100) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(175838397709,175838397717),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110101 : RayRectangle := box_0001011010.half true true

private theorem check_00010110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_omitted (r:=box_00010110101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(78251337374,78251337380),
    (2504042796019,2504042796085),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 true check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half false false

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_omitted (r:=box_000101110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101111 : RayRectangle := box_00010111.half false true

private def box_0001011110 : RayRectangle := box_000101111.half true false

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_omitted (r:=box_0001011110) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011111 : RayRectangle := box_000101111.half true true

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_omitted (r:=box_0001011111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 true check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 false check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw498 := cornerPower qLo qHi (1937683/33554432:ℚ) (108912064131,108912064137) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (27103507/33554432:ℚ) (7129109726798,7129109726817) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (23228141/33554432:ℚ) (5582456155129,5582456155154) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (18714899/33554432:ℚ) (3963812456977,3963812457005) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw308,pw333,![pw498,pw499,pw500,pw501]⟩

private def shift_000110 : Fin 3 → ℚ := ![(439207/4194304:ℚ), (3851735/16777216:ℚ), (-354069/524288:ℚ)]

private def mixed_000110 : ℚ := (163057/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt94 pt67 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw412,pw68,pw18,pw88] (by decide +kernel) (gx:=gap47Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half false false

private def box_00011100 : RayRectangle := box_0001110.half true false

private def pw502 := cornerPower qLo qHi (3874433/33554432:ℚ) (326611524516,326611524527) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (29040257/33554432:ℚ) (7953247484293,7953247484308) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (25485695/33554432:ℚ) (6466522964593,6466522964615) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (16457345/33554432:ℚ) (3233167947292,3233167947320) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw142,pw333,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (446279/33554432:ℚ) (10626322715,10626322718) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (29806407/33554432:ℚ) (8288369618843,8288369618856) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (24719545/33554432:ℚ) (6161132482138,6161132482161) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (13029191/33554432:ℚ) (2232780275767,2232780275792) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw142,pw69,![pw506,pw507,pw508,pw509]⟩

private def pw510 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_00011100 : Fin 3 → ℚ := ![(224927/1048576:ℚ), (5558851/16777216:ℚ), (-495737/2097152:ℚ)]

private def mixed_00011100 : ℚ := (167053/262144:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt99 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw510,pw16,pw54,pw317] (by decide +kernel) (gx:=gap20Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_00011101 : RayRectangle := box_0001110.half true true

private def pw511 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (720433/33554432:ℚ) (22700468947,22700468951) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (32833999/33554432:ℚ) (9661842809350,9661842809355) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (25886257/33554432:ℚ) (6628349838996,6628349839017) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (7668175/33554432:ℚ) (963712086497,963712086515) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw43,pw511,![pw512,pw513,pw514,pw515]⟩

private def pw516 := cornerPower qLo qHi (650895/8388608:ℚ) (173943406738,173943406745) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (7737713/8388608:ℚ) (8798402419538,8798402419548) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (5893775/8388608:ℚ) (5715194789159,5715194789183) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (2494833/8388608:ℚ) (1463126926135,1463126926157) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw142,pw511,![pw516,pw517,pw518,pw519]⟩

private def gap71Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap71 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw520 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_00011101 : Fin 3 → ℚ := ![(214005/2097152:ℚ), (4757901/16777216:ℚ), (-1296687/2097152:ℚ)]

private def mixed_00011101 : ℚ := (-17199/65536:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt103 pt102 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw520,pw19,pw37,pw412] (by decide +kernel) (gx:=gap20Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 true check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half false true

private def pw521 := cornerPower qLo qHi (4622429/33554432:ℚ) (432054018778,432054018791) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (28932003/33554432:ℚ) (7906308576932,7906308576948) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (21399645/33554432:ℚ) (4902167639104,4902167639130) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (12154787/33554432:ℚ) (1999988567404,1999988567429) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw308,pw511,![pw521,pw522,pw523,pw524]⟩

private def gap72Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap72 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw525 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0001111 : Fin 3 → ℚ := ![(78303/2097152:ℚ), (4079391/16777216:ℚ), (-673551/1048576:ℚ)]

private def mixed_0001111 : ℚ := (-82099/524288:ℚ)

private def form_0001111 : CornerBilinear := cornerBilinearOf 1 shift_0001111 mixed_0001111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111) (cross:=mixed_0001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111) (ps:=profiles) box_0001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt104 pt100 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw525,pw68,pw88,pw243] (by decide +kernel) (gx:=gap46Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 false check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half false false

private def box_00100000 : RayRectangle := box_0010000.half true false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half false false

private def pw526 := cornerPower qLo qHi (300529/8388608:ℚ) (51104088538,51104088542) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (8689137/8388608:ℚ) (10573747047589,10573747047596) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (8088079/8388608:ℚ) (9438153509136,9438153509143) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw511,![pw526,pw527,pw528,pw526]⟩

private def pw529 := cornerPower qLo qHi (43675/16777216:ℚ) (801096895,801096898) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (17782117/16777216:ℚ) (10965837530457,10965837530467) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (15772315/16777216:ℚ) (9067430730981,9067430730990) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw529,pw530,pw531,pw529]⟩

private def pw532 := cornerPower qLo qHi (410131/33554432:ℚ) (9294808951,9294808954) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (33964563/33554432:ℚ) (10194419090536,10194419090540) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (31047149/33554432:ℚ) (8841829218458,8841829218469) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (2507283/33554432:ℚ) (163857372236,163857372244) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw60,pw511,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (407705/16777216:ℚ) (27623453433,27623453437) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (17418087/16777216:ℚ) (10612167014571,10612167014578) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (15087769/16777216:ℚ) (8451647203163,8451647203175) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (640871/16777216:ℚ) (56572265304,56572265309) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw60,pw17,![pw536,pw537,pw538,pw539]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw68.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap74Cap : ℚ := 4*(pw36.cert.values.hi)

private theorem gap74 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_uniform pw36 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw540 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def shift_0010000000 : Fin 3 → ℚ := ![(256591/1048576:ℚ), (1326893/4194304:ℚ), (390955/524288:ℚ)]

private def mixed_0010000000 : ℚ := (63925/65536:ℚ)

private def form_0010000000 : CornerBilinear := cornerBilinearOf 1 shift_0010000000 mixed_0010000000

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000) (cross:=mixed_0010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000) (ps:=profiles) box_0010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw540,pw77,pw16,pw520] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_0010000001 : RayRectangle := box_001000000.half false true

private theorem check_0010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def pw541 := cornerPower qLo qHi (777947/16777216:ℚ) (76917426778,76917426784) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (18096421/16777216:ℚ) (11274626088515,11274626088527) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (15458011/16777216:ℚ) (8782714668437,8782714668447) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw0,pw69,![pw541,pw542,pw543,pw541]⟩

private def pw544 := cornerPower qLo qHi (1663119/33554432:ℚ) (85486753067,85486753073) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (33988465/33554432:ℚ) (10205792195785,10205792195790) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (28926095/33554432:ℚ) (7903749821385,7903749821400) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (2531185/33554432:ℚ) (166340068010,166340068017) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw544,pw545,pw546,pw547]⟩

private def pw548 := cornerPower qLo qHi (420323/4194304:ℚ) (260916063019,260916063029) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (4298269/4194304:ℚ) (10395706152479,10395706152484) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (3566051/4194304:ℚ) (7732215696880,7732215696896) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (103965/4194304:ℚ) (28504302072,28504302076) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw3,pw69,![pw548,pw549,pw550,pw551]⟩

private def gap75Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw540.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw540 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw552 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_001000001 : Fin 3 → ℚ := ![(47019/131072:ℚ), (3699813/8388608:ℚ), (-283417/131072:ℚ)]

private def mixed_001000001 : ℚ := (-230921/131072:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 1 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt110 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw492,pw552,pw16,pw520] (by decide +kernel) (gx:=gap1Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half true true

private def pw553 := cornerPower qLo qHi (1248967/8388608:ℚ) (488670140173,488670140186) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (9236793/8388608:ℚ) (11649332973542,11649332973557) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (7540423/8388608:ℚ) (8445501503043,8445501503055) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw0,pw333,![pw553,pw554,pw555,pw553]⟩

private def pw556 := cornerPower qLo qHi (6936285/33554432:ℚ) (822050083022,822050083039) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (35006755/33554432:ℚ) (10694646206339,10694646206347) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (27907805/33554432:ℚ) (7467317633900,7467317633917) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (2741981/33554432:ℚ) (188824936964,188824936972) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw3,pw333,![pw556,pw557,pw558,pw559]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw492.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw492 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001 : Fin 3 → ℚ := ![(424189/2097152:ℚ), (659699/2097152:ℚ), (-1206319/1048576:ℚ)]

private def mixed_00100001 : ℚ := (-133727/262144:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 1 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt113 pt112 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw497,pw334,pw68,pw525] (by decide +kernel) (gx:=gap1Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 true check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half false true

private def box_00100010 : RayRectangle := box_0010001.half true false

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_omitted (r:=box_00100010) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100011 : RayRectangle := box_0010001.half true true

private theorem check_00100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_omitted (r:=box_00100011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 true check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 false check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def pw560 := cornerPower qLo qHi (385163/1048576:ℚ) (2044617514550,2044617514574) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (1187701/1048576:ℚ) (12183102471313,12183102471332) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (909451/1048576:ℚ) (7980252884433,7980252884448) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw0,pw308,![pw560,pw561,pw562,pw560]⟩

private def pw563 := cornerPower qLo qHi (14371833/33554432:ℚ) (2608296792816,2608296792843) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (35959815/33554432:ℚ) (11159788157704,11159788157715) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (26954745/33554432:ℚ) (7067190926623,7067190926643) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (10177529/33554432:ℚ) (1509450838188,1509450838210) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw3,pw308,![pw563,pw564,pw565,pw566]⟩

private def gap77Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw470.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw470 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw567 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_0010010 : Fin 3 → ℚ := ![(262935/2097152:ℚ), (138655/524288:ℚ), (-996161/1048576:ℚ)]

private def mixed_0010010 : ℚ := (-13275/65536:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 1 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt115 pt114 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw387,pw567,pw59,pw428] (by decide +kernel) (gx:=gap1Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_0010011 : RayRectangle := box_001001.half false true

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw568 := cornerPower qLo qHi (4993805/16777216:ℚ) (1465051037867,1465051037889) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (15977715/16777216:ℚ) (9255300254926,9255300254934) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (11285261/16777216:ℚ) (5334040646761,5334040646786) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (1297651/16777216:ℚ) (173067662624,173067662631) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw142,pw333,![pw568,pw569,pw570,pw571]⟩

private def pw572 := cornerPower qLo qHi (3037095/8388608:ℚ) (1998317911884,1998317911909) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (7448665/8388608:ℚ) (8283192890486,8283192890500) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (5134247/8388608:ℚ) (4592669195865,4592669195892) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (1157209/8388608:ℚ) (433003568058,433003568070) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw308,pw333,![pw572,pw573,pw574,pw575]⟩

private def gap78Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap78 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010101 : Fin 3 → ℚ := ![(78303/2097152:ℚ), (4079391/16777216:ℚ), (-3899331/4194304:ℚ)]

private def mixed_0010101 : ℚ := (-141921/524288:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt117 pt105 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw428,pw16,pw87,pw428] (by decide +kernel) (gx:=gap46Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted (r:=box_001011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw576 := cornerPower qLo qHi (13778363/16777216:ℚ) (7318977353746,7318977353764) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (19776069/16777216:ℚ) (12977712149594,12977712149619) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw576,pw577,pw576,pw576]⟩

private def pw578 := cornerPower qLo qHi (29765273/33554432:ℚ) (8270247705368,8270247705381) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (37343591/33554432:ℚ) (11848057760630,11848057760647) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (25570969/33554432:ℚ) (6500849864105,6500849864127) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw578,pw579,pw580,pw580]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw317.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw581 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(212465/2097152:ℚ), (2303007/8388608:ℚ), (-4069171/4194304:ℚ)]

private def mixed_001100 : ℚ := (-80965/524288:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt119 pt116 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw581,pw18,pw54] (by decide +kernel) (gx:=gap1Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private theorem check_001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_omitted (r:=box_001101) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (4444444444440,4444444444509),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_omitted (r:=box_00111) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw582 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw333,pw0,![pw582,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (8851137/33554432:ℚ) (1209766737079,1209766737099) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (24703295/33554432:ℚ) (6154714346156,6154714346179) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (17239745/33554432:ℚ) (3480155464789,3480155464817) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (16314687/33554432:ℚ) (3188860185903,3188860185930) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw333,pw511,![pw585,pw586,pw587,pw588]⟩

private def gap80Cap : ℚ := 4*(pw308.cert.values.hi)

private theorem gap80 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_uniform pw308 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw589 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-8601/1048576:ℚ), (3697371/16777216:ℚ), (-6116459/8388608:ℚ)]

private def mixed_0100 : ℚ := (-58445/2097152:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 1 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt105 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw18,pw88,pw589] (by decide +kernel) (gx:=gap68Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def pw590 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw511,pw0,![pw590,pw590,pw591,pw592]⟩

private def pw593 := cornerPower qLo qHi (13351497/33554432:ℚ) (2320953397603,2320953397629) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (20202935/33554432:ℚ) (4474830749414,4474830749441) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw511,pw511,![pw593,pw594,pw593,pw594]⟩

private def pw595 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-38257/524288:ℚ), (3425719/16777216:ℚ), (-1564571/2097152:ℚ)]

private def mixed_0101 : ℚ := (-100135/1048576:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt122 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw53,pw131,pw595] (by decide +kernel) (gx:=gap72Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw596 := cornerPower qLo qHi (9936585/16777216:ℚ) (4359617439839,4359617439866) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (15229239/16777216:ℚ) (8577594119903,8577594119915) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (1547977/16777216:ℚ) (228894055114,228894055123) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw308,pw308,![pw596,pw597,pw596,pw598]⟩

private def pw599 := cornerPower qLo qHi (24310201/33554432:ℚ) (6000210981703,6000210981727) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (26021447/33554432:ℚ) (6683299132385,6683299132406) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (15921593/33554432:ℚ) (3067942344227,3067942344255) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (855623/33554432:ℚ) (29813561493,29813561497) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw333,pw308,![pw599,pw600,pw601,pw602]⟩

private def gap81Cap : ℚ := 4*(pw333.cert.values.hi)

private theorem gap81 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_uniform pw333 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(-8601/1048576:ℚ), (3697371/16777216:ℚ), (-7278779/8388608:ℚ)]

private def mixed_01100 : ℚ := (-208323/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt125 pt122 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw68,pw131,pw317] (by decide +kernel) (gx:=gap68Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted (r:=box_01101) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw603 := cornerPower qLo qHi (20009461/16777216:ℚ) (13221300888683,13221300888711) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (13544971/16777216:ℚ) (7123455346468,7123455346487) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (7426549/16777216:ℚ) (2748082159929,2748082159956) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw333,pw0,![pw603,pw604,pw605,pw605]⟩

private def pw606 := cornerPower qLo qHi (22357299/16777216:ℚ) (15763183627716,15763183627767) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (11197133/16777216:ℚ) (5268171282935,5268171282960) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (5580083/16777216:ℚ) (1746877040287,1746877040310) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw511,pw0,![pw606,pw607,pw608,pw608]⟩

private def gap82Cap : ℚ := 4*(pw308.cert.values.hi)

private theorem gap82 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_uniform pw308 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw609 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(-38257/524288:ℚ), (3425719/16777216:ℚ), (-14585885/16777216:ℚ)]

private def mixed_0111 : ℚ := (-48829/1048576:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt127 pt124 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw609,pw37,pw282,pw151] (by decide +kernel) (gx:=gap72Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw610 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw610,pw610,pw610,pw611]⟩

private def pw612 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw612,pw613,pw613,pw613]⟩

private def gap83Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap83 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw614 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_1 : Fin 3 → ℚ := ![(-3868759/33554432:ℚ), (4782121/33554432:ℚ), (-27102453/33554432:ℚ)]

private def mixed_1 : ℚ := (-5486607/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt128 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw614,pw98,pw282,pw614] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox10100101Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100101Ray1.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

